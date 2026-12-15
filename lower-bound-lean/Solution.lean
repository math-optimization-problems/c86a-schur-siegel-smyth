module

public import AuxCommon.EnergyProof
public import Trace86.Reduction
public import Trace86.Cert.EnergyAssembly
public import Trace86.Cert.PanelAssembly
public import Trace86.Cert.RightTailProof


@[expose] public section

open MeasureTheory Set Real Polynomial AuxCommon Trace86 Trace86.Fmm Trace86.Cert

namespace Trace86

theorem c86a_schur_siegel_smyth_lower_bound (ε : ℝ) (hε : 0 < ε) :
    (TPTraceLe ((901112341 : ℝ) / 500000000 - ε)).Finite := by
  have hD := certDataValid
  have : IsProbabilityMeasure nuCert :=
    isProbabilityMeasure_nuPw hD.1 hD.2.1 cert_total_mass sCert_pos
  have hsupp : CompactSupp nuCert := compactSupp_nuPw hD.1 sCert
  have hGm : ∀ k ≤ N_SEGS, GCert k ≤ 1000 := fun k hk =>
    (checkKnotsAndHeights_extract (N_SEGS + 1) 0 knotsAndHeights_ok k (Nat.zero_le _) (by omega)).2.2.2
  have hK : 0 < 2 * (1000 : ℝ) / sCert := div_pos (by norm_num) sCert_pos
  have hdisc : DiscBound nuCert (2 * (1000 : ℝ) / sCert) :=
    discBound_nuPw hD.1 hD.2.1 hGm sCert_pos
  have hQne0 : ∀ j : Fin 17, certQ j ≠ 0 := fun j => (certQ_props j).1
  have hF : ∀ x : ℝ, 0 < x → (∀ j : Fin 17, eval (x : ℂ) (toC (certQ j)) ≠ 0) →
      0 ≤ x - targetCert - ∑ j : Fin 17, certW j * Real.log ‖eval (x : ℂ) (toC (certQ j))‖ -
        sCert * (2 * logPot nuCert x - logEnergy nuCert) := by
    intro x hxpos hQneC
    have hQneR : ∀ j : Fin 17, evalR (certQ j) x ≠ 0 := fun j h0 => by
      apply hQneC j
      rw [eval_toC_ofReal, h0, Complex.ofReal_zero]
    have hnorm_sum : ∑ j : Fin 17, certW j * Real.log ‖eval (x : ℂ) (toC (certQ j))‖ =
        ∑ j : Fin 17, certW j * Real.log |evalR (certQ j) x| :=
      Finset.sum_congr rfl fun j _ => by rw [norm_eval_toC_ofReal]
    have hpot : sCert * (2 * logPot nuCert x) =
        2 * ∫ y, Real.log |x - y| * pwLin N_SEGS eCert GCert y := by
      unfold nuCert
      rw [logPot_nuPw hD.2.1 sCert_pos]
      field_simp [sCert_pos.ne']
    have hE := cert_energy_lower_bound
    have haux : 0 ≤ (eLoCert - targetCert) + x -
        2 * (∫ y, Real.log |x - y| * pwLin N_SEGS eCert GCert y) -
        ∑ j : Fin 17, certW j * Real.log |evalR (certQ j) x| := by
      rcases le_total x 8 with hx8 | hx8
      · exact (cert_aux_pos_on_0_8 hxpos.le hx8 hQneR).le
      · exact cert_aux_nonneg_on_ge_8 hx8
    rw [hnorm_sum]
    have hmul : sCert * (2 * logPot nuCert x - logEnergy nuCert) =
        sCert * (2 * logPot nuCert x) - sCert * logEnergy nuCert := mul_sub _ _ _
    rw [hmul, hpot]
    linarith
  have htarget : targetCert = (901112341 : ℝ) / 500000000 := by
    unfold targetCert TARGET_NUM TARGET_DEN; norm_num
  rw [← htarget]
  exact cor_trace AuxCommon.energySmoothing certQ certW sCert targetCert (2 * 1000 / sCert)
    nuCert hQne0 certW_nonneg sCert_pos.le hK hsupp hdisc hF ε hε

end Trace86

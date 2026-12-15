module

public import Trace86.SmithRealRounding
public import Trace86.Cert.PanelAssembly

@[expose] public section

open MeasureTheory Set Real Polynomial AuxCommon Trace86 Trace86.Fmm Trace86.Cert

namespace Trace86

theorem c86a_schur_siegel_smyth_upper_bound :
    (TPTraceLe ((1805479825440 : ℝ) / 1000000000000)).Infinite := by
  have : IsProbabilityMeasure bdCert.meas := bdCert.isProbabilityMeasure
  have hprops := boundedDensity_logPot_props bdCert.hab.le bdCert.hM_pos.le
    bdCert.hρ_meas bdCert.hρ_nonneg bdCert.hρ_le bdCert.hρ_supp
  have harith := Trace86.arithmetic_of_minPrinciple bdCert.hab bdCert.meas
    bdCert.supp_compl hprops.1 hprops.2.1 hprops.2.2
    certQ certW certQ_irreducible certW_nonneg cert_weighted_deg_lt
    certQ_u2_nonneg cert_u1_on_ab
  have hU : upperBoundCert = (1805479825440 : ℝ) / 1000000000000 := by
    unfold upperBoundCert UPPER_BOUND_NUM UPPER_BOUND_DEN; norm_num
  rw [← hU]
  exact bdCert.smith_upper_bound_of_boundedDensity aCert_pos span_gt_four
    (fun P hP => (harith P hP).2.2) cert_mean_lt_upperBound

end Trace86

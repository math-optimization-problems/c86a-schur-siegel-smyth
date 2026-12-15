module

public import Trace86.RabinIrred
public import Trace86.ComplexPotCert
public import Trace86.Cert.TreeValid
public import Trace86.Cert.Polys
public import Trace86.Cert.U2Roots
public import Trace86.Cert.U2Check00
public import Trace86.Cert.U2Check01
public import Trace86.Cert.U2Check02
public import Trace86.Cert.U2Check03
public import Trace86.Cert.U2Check04
public import Trace86.Cert.U2Check05
public import Trace86.Cert.U2Check06
public import Trace86.Cert.U2Check07

@[expose] public section

open MeasureTheory Set Real Polynomial AuxCore AuxCommon Trace86 Trace86.Fmm Trace86.ComplexPotCert

namespace Trace86.Cert

noncomputable def certQ (j : Fin N_POLYS) : ℤ[X] :=
  Trace86.listToPolyZ (auxCsList.getD j.val [])

noncomputable def certW (j : Fin N_POLYS) : ℝ :=
  (auxWNumList.getD j.val 0 : ℝ) / (WEIGHT_DEN : ℝ)

noncomputable def certW2List : List ℝ :=
  (List.finRange N_POLYS).map (fun j => 2 * certW j)

theorem WEIGHT_DEN_pos : (0 : ℝ) < (WEIGHT_DEN : ℝ) := by unfold WEIGHT_DEN; positivity

theorem certPolys_length : certPolys.length = N_POLYS := rfl
theorem certW2List_length : certW2List.length = N_POLYS := by simp [certW2List]

theorem certW2List_getD (j : Fin N_POLYS) : certW2List.getD j.val 0 = 2 * certW j := by
  simp only [certW2List, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : j.val < (List.finRange N_POLYS).length),
    List.getElem_finRange, Option.map_some, Option.getD_some]
  congr 1

theorem certW_nonneg (j : Fin N_POLYS) : 0 ≤ certW j := by
  unfold certW; exact div_nonneg (Nat.cast_nonneg _) WEIGHT_DEN_pos.le

theorem polyOfListZ_eq_listToPolyZ : ∀ cs : List Int,
    ComplexPotCert.polyOfListZ cs = Trace86.listToPolyZ cs
  | [] => rfl
  | c :: cs => by
    unfold ComplexPotCert.polyOfListZ Trace86.listToPolyZ
    rw [polyOfListZ_eq_listToPolyZ cs]

private theorem evalHighToLow_foldl (x : ℝ) : ∀ (cs : List Int) (a : ℝ),
    cs.foldl (fun acc (ci : Int) => acc * x + (ci : ℝ)) a =
      (do let y ← cs; pure (y : ℝ)).foldl (fun acc ci => acc * x + ci) a
  | [], _ => rfl
  | c :: cs, a => evalHighToLow_foldl x cs (a * x + (c : ℝ))

private theorem evalR_listToPolyZ_eq_foldr (x : ℝ) : ∀ cs : List Int,
    evalR (Trace86.listToPolyZ cs) x = cs.foldr (fun (ci : Int) acc => (ci : ℝ) + x * acc) 0
  | [] => by simp [Trace86.listToPolyZ, evalR]
  | c :: cs => by
    simp only [Trace86.listToPolyZ, evalR, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Int.coe_castRingHom, List.foldr_cons]
    have ih := evalR_listToPolyZ_eq_foldr x cs
    unfold evalR at ih; rw [ih]

theorem evalHighToLow_reverse_eq_evalR (cs : List Int) (x : ℝ) :
    evalHighToLow cs.reverse x = evalR (Trace86.listToPolyZ cs) x := by
  rw [evalR_listToPolyZ_eq_foldr]
  have hrev : cs.foldr (fun (ci : Int) acc => (ci : ℝ) + x * acc) 0 =
      cs.reverse.foldl (fun acc (ci : Int) => acc * x + (ci : ℝ)) 0 := by
    rw [List.foldl_reverse]
    have hcongr : (fun (ci : Int) (acc : ℝ) => (ci : ℝ) + x * acc) =
        (fun (ci : Int) (acc : ℝ) => acc * x + (ci : ℝ)) := by
      funext ci acc; ring
    rw [hcongr]
  rw [hrev]
  cases h : cs.reverse with
  | nil => simp [evalHighToLow]
  | cons c rest =>
    simp only [evalHighToLow, List.foldl_cons, zero_mul, zero_add]
    exact (evalHighToLow_foldl x rest (c : ℝ)).symm

theorem certPolys_match_check :
    (List.finRange N_POLYS).all (fun j =>
      let p := certPolys.getD j.val ([], ivZero)
      let cs := auxCsList.getD j.val []
      let qn := auxWNumList.getD j.val 0
      decide (p.1 = cs.reverse) &&
      decide (p.2.1 * (WEIGHT_DEN : Int) ≤ ((2 * qn * S : Nat) : Int)) &&
      decide (((2 * qn * S : Nat) : Int) ≤ p.2.2 * (WEIGHT_DEN : Int)) &&
      decide (0 < p.1.length) &&
      decide (p.1.length ≤ 21) &&
      p.1.all (fun c => decide (c.natAbs ≤ 16777215))) = true := by
  decide +kernel

theorem certPolys_eval_eq (j : Fin N_POLYS) (x : ℝ) :
    evalHighToLow (certPolys.getD j.val ([], ivZero)).1 x = evalR (certQ j) x := by
  have h := List.all_eq_true.mp certPolys_match_check j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.1.1.1, evalHighToLow_reverse_eq_evalR]
  rfl

theorem certW2_inIv (j : Fin N_POLYS) :
    InIv (2 * certW j) (certPolys.getD j.val ([], ivZero)).2 := by
  have h := List.all_eq_true.mp certPolys_match_check j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (((certPolys.getD j.val ([], ivZero)).2.1 : Int) : ℝ) * (WEIGHT_DEN : ℝ) ≤
      (S : ℝ) * (2 * (auxWNumList.getD j.val 0 : ℝ)) := by
    have := (show (((certPolys.getD j.val ([], ivZero)).2.1 * (WEIGHT_DEN : Int) : Int) : ℝ) ≤
      (((2 * auxWNumList.getD j.val 0 * S : Nat) : Int) : ℝ) by exact_mod_cast h.1.1.1.1.2)
    push_cast at this ⊢; linarith
  have h2 : (S : ℝ) * (2 * (auxWNumList.getD j.val 0 : ℝ)) ≤
      (((certPolys.getD j.val ([], ivZero)).2.2 : Int) : ℝ) * (WEIGHT_DEN : ℝ) := by
    have := (show (((2 * auxWNumList.getD j.val 0 * S : Nat) : Int) : ℝ) ≤
      (((certPolys.getD j.val ([], ivZero)).2.2 * (WEIGHT_DEN : Int) : Int) : ℝ) by exact_mod_cast h.1.1.1.2)
    push_cast at this ⊢; linarith
  unfold InIv certW
  have hrew : (S : ℝ) * (2 * ((auxWNumList.getD j.val 0 : ℝ) / (WEIGHT_DEN : ℝ))) =
      ((S : ℝ) * (2 * (auxWNumList.getD j.val 0 : ℝ))) / (WEIGHT_DEN : ℝ) := by ring
  rw [hrew]
  exact ⟨(le_div_iff₀ WEIGHT_DEN_pos).mpr h1, (div_le_iff₀ WEIGHT_DEN_pos).mpr h2⟩

theorem certQ_irreducible (j : Fin N_POLYS) : Irreducible (certQ j) := by
  fin_cases j
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_00 auxFLit_00 auxQ0_00 auxFrob_00 auxTrace_00 auxWits_00 auxRabin_00
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_01 auxFLit_01 auxQ0_01 auxFrob_01 auxTrace_01 auxWits_01 auxRabin_01
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_02 auxFLit_02 auxQ0_02 auxFrob_02 auxTrace_02 auxWits_02 auxRabin_02
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_03 auxFLit_03 auxQ0_03 auxFrob_03 auxTrace_03 auxWits_03 auxRabin_03
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_04 auxFLit_04 auxQ0_04 auxFrob_04 auxTrace_04 auxWits_04 auxRabin_04
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_05 auxFLit_05 auxQ0_05 auxFrob_05 auxTrace_05 auxWits_05 auxRabin_05
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_06 auxFLit_06 auxQ0_06 auxFrob_06 auxTrace_06 auxWits_06 auxRabin_06
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_07 auxFLit_07 auxQ0_07 auxFrob_07 auxTrace_07 auxWits_07 auxRabin_07
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_08 auxFLit_08 auxQ0_08 auxFrob_08 auxTrace_08 auxWits_08 auxRabin_08
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_09 auxFLit_09 auxQ0_09 auxFrob_09 auxTrace_09 auxWits_09 auxRabin_09
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_10 auxFLit_10 auxQ0_10 auxFrob_10 auxTrace_10 auxWits_10 auxRabin_10
  · exact irreducible_of_checkRabinCertTrace (p := 3) (invLc := 1) (by decide) auxCs_11 auxFLit_11 auxQ0_11 auxFrob_11 auxTrace_11 auxWits_11 auxRabin_11
  · exact irreducible_of_checkRabinCertTrace (p := 7) (invLc := 1) (by decide) auxCs_12 auxFLit_12 auxQ0_12 auxFrob_12 auxTrace_12 auxWits_12 auxRabin_12
  · exact irreducible_of_checkRabinCertTrace (p := 3) (invLc := 1) (by decide) auxCs_13 auxFLit_13 auxQ0_13 auxFrob_13 auxTrace_13 auxWits_13 auxRabin_13
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_14 auxFLit_14 auxQ0_14 auxFrob_14 auxTrace_14 auxWits_14 auxRabin_14
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_15 auxFLit_15 auxQ0_15 auxFrob_15 auxTrace_15 auxWits_15 auxRabin_15
  · exact irreducible_of_checkRabinCertTrace (p := 17) (invLc := 1) (by decide) auxCs_16 auxFLit_16 auxQ0_16 auxFrob_16 auxTrace_16 auxWits_16 auxRabin_16
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_17 auxFLit_17 auxQ0_17 auxFrob_17 auxTrace_17 auxWits_17 auxRabin_17
  · exact irreducible_of_checkRabinCertTrace (p := 11) (invLc := 1) (by decide) auxCs_18 auxFLit_18 auxQ0_18 auxFrob_18 auxTrace_18 auxWits_18 auxRabin_18
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_19 auxFLit_19 auxQ0_19 auxFrob_19 auxTrace_19 auxWits_19 auxRabin_19
  · exact irreducible_of_checkRabinCertTrace (p := 31) (invLc := 1) (by decide) auxCs_20 auxFLit_20 auxQ0_20 auxFrob_20 auxTrace_20 auxWits_20 auxRabin_20
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_21 auxFLit_21 auxQ0_21 auxFrob_21 auxTrace_21 auxWits_21 auxRabin_21
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_22 auxFLit_22 auxQ0_22 auxFrob_22 auxTrace_22 auxWits_22 auxRabin_22
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_23 auxFLit_23 auxQ0_23 auxFrob_23 auxTrace_23 auxWits_23 auxRabin_23
  · exact irreducible_of_checkRabinCertTrace (p := 5) (invLc := 1) (by decide) auxCs_24 auxFLit_24 auxQ0_24 auxFrob_24 auxTrace_24 auxWits_24 auxRabin_24
  · exact irreducible_of_checkRabinCertTrace (p := 3) (invLc := 1) (by decide) auxCs_25 auxFLit_25 auxQ0_25 auxFrob_25 auxTrace_25 auxWits_25 auxRabin_25
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_26 auxFLit_26 auxQ0_26 auxFrob_26 auxTrace_26 auxWits_26 auxRabin_26
  · exact irreducible_of_checkRabinCertTrace (p := 2) (invLc := 1) (by decide) auxCs_27 auxFLit_27 auxQ0_27 auxFrob_27 auxTrace_27 auxWits_27 auxRabin_27

theorem certQ_u2_nonneg (j : Fin N_POLYS) :
    0 ≤ ∫ y : ℝ, Real.log |evalR (certQ j) y| ∂bdCert.meas := by
  have hprops := boundedDensity_logPot_props bdCert.hab.le bdCert.hM_pos.le
    bdCert.hρ_meas bdCert.hρ_nonneg bdCert.hρ_le bdCert.hρ_supp
  have hnoatom : ∀ x : ℝ, bdCert.meas {x} = 0 := hprops.1
  have hlogint : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) bdCert.meas := hprops.2.1
  have : IsProbabilityMeasure bdCert.meas := bdCert.isProbabilityMeasure
  fin_cases j
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_00_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_01_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_02_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_03_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_04_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_05_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_06_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_07_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_08_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_09_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_10_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_11_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_12_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_13_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_14_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_15_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_16_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_17_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_18_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_19_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_20_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_21_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_22_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_23_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_24_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_25_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_26_ok).2.2
  · simpa [certQ, auxCsList, polyOfListZ_eq_listToPolyZ] using (checkPolyU2_sound certDataValid certTreeValid certTree_root_bounds.1 certTree_root_bounds.2 bdCert.meas bdCert_integral_eq hnoatom hlogint (measurable_pwLin N_SEGS eCert GCert) pwLin_cert_nonneg pwLin_cert_le_1000 pwLin_cert_supp_08 u2Check_27_ok).2.2

theorem cert_weighted_deg_lt :
    ∑ j : Fin N_POLYS, certW j * ((certQ j).natDegree : ℝ) < 1 := by
  have hle_sum : ∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * (certQ j).natDegree ≤
      ∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * ((auxCsList.getD j.val []).length - 1) :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (natDegree_listToPolyZ_le _)
  have hsum_val : ∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * ((auxCsList.getD j.val []).length - 1) = 901922453733 := by
    decide +kernel
  have hlt_nat : ∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * (certQ j).natDegree < WEIGHT_DEN :=
    lt_of_le_of_lt (hsum_val ▸ hle_sum) (Nat.blt_eq.mp aux_weighted_deg_lt)
  have hlt_R : ((∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * (certQ j).natDegree : ℕ) : ℝ) < (WEIGHT_DEN : ℝ) := by
    exact_mod_cast hlt_nat
  have heq : ∑ j : Fin N_POLYS, certW j * ((certQ j).natDegree : ℝ) =
      ((∑ j : Fin N_POLYS, auxWNumList.getD j.val 0 * (certQ j).natDegree : ℕ) : ℝ) / (WEIGHT_DEN : ℝ) := by
    unfold certW; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, div_lt_one WEIGHT_DEN_pos]
  exact hlt_R


def sumIvAbs (l : List Iv) : Nat :=
  l.foldl (fun a x => a + (ivAbsHi x).natAbs) 0

private theorem sumIvAbs_foldl_shift : ∀ (l : List Iv) (a : Nat),
    l.foldl (fun acc x => acc + (ivAbsHi x).natAbs) a = a + sumIvAbs l := by
  intro l
  induction l with
  | nil => intro a; simp [sumIvAbs]
  | cons x xs ih =>
    intro a
    unfold sumIvAbs
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih ((ivAbsHi x).natAbs)]
    omega

private theorem sumIvAbs_cons (x : Iv) (xs : List Iv) :
    sumIvAbs (x :: xs) = (ivAbsHi x).natAbs + sumIvAbs xs := by
  unfold sumIvAbs; simp only [List.foldl_cons, Nat.zero_add]; exact sumIvAbs_foldl_shift xs _

private theorem ivAbsHi_eq (x : Iv) : ivAbsHi x = max (-x.1) x.2 := rfl
private theorem ivAdd_eq (x y : Iv) : ivAdd x y = (x.1 + y.1, x.2 + y.2) := rfl

private theorem ivAbsHi_pt (a : Int) : (ivAbsHi (a, a)).natAbs = a.natAbs := by
  rw [ivAbsHi_eq]; dsimp only
  rcases le_total 0 a with h | h
  · rw [max_eq_right (by omega)]
  · rw [max_eq_left (by omega), Int.natAbs_neg]

private theorem ivAbsHi_ivAdd {x y : Iv} (hx : x.1 ≤ x.2) (hy : y.1 ≤ y.2) :
    (ivAbsHi (ivAdd x y)).natAbs ≤ (ivAbsHi x).natAbs + (ivAbsHi y).natAbs := by
  rw [ivAdd_eq, ivAbsHi_eq, ivAbsHi_eq, ivAbsHi_eq]; dsimp only; simp only [max_def]; split_ifs <;> omega

private theorem ivMul_pt_valid (x : Iv) (hx : x.1 ≤ x.2) (c : Int) :
    (ivMul x (c, c)).1 ≤ (ivMul x (c, c)).2 := by
  rw [ivMul_eq_corners hx le_rfl]
  unfold min4 max4; dsimp only
  have hmn_mx : min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) ≤
      max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hf1 := fshrS_le (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
  have hc1 := le_cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
  have hR : (fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) : ℝ) ≤
      (cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) : ℝ) := by
    have hmnR : ((min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) : Int) : ℝ) / S ≤
        ((max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) : Int) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmn_mx) Sr_pos.le
    linarith
  exact_mod_cast hR

private theorem ivAbsHi_ivMul_pt {x : Iv} {c : Int} {K : Nat} (hx : x.1 ≤ x.2) (hc : c.natAbs ≤ K * S) :
    (ivAbsHi (ivMul x (c, c))).natAbs ≤ K * (ivAbsHi x).natAbs + 1 := by
  have hS : (0 : Int) < SI := by decide
  have hSI : SI = (S : Int) := rfl
  have hcI : -((K : Int) * SI) ≤ c ∧ c ≤ (K : Int) * SI := by
    have hcZ : (c.natAbs : Int) ≤ ((K * S : Nat) : Int) := Nat.cast_le.mpr hc
    push_cast at hcZ; rw [← hSI] at hcZ
    exact abs_le.mp hcZ
  have hx1 : -((ivAbsHi x : Int)) ≤ x.1 ∧ x.1 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hx2 : -((ivAbsHi x : Int)) ≤ x.2 ∧ x.2 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hmul_bnd : ∀ a : Int, -((ivAbsHi x : Int)) ≤ a → a ≤ ivAbsHi x →
      -((K : Int) * (ivAbsHi x) * SI) ≤ a * c ∧ a * c ≤ (K : Int) * (ivAbsHi x) * SI := by
    intro a ha1 ha2
    have hK0 : (0 : Int) ≤ (K : Int) * SI := by positivity
    have habs : a * c ≤ (ivAbsHi x) * ((K : Int) * SI) ∧ -((ivAbsHi x) * ((K : Int) * SI)) ≤ a * c := by
      constructor <;> nlinarith
    constructor <;> linarith
  have h1 := hmul_bnd x.1 hx1.1 hx1.2
  have h2 := hmul_bnd x.2 hx2.1 hx2.2
  have hmin : -((K : Int) * (ivAbsHi x) * SI) ≤ min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) := by
    simp only [le_min_iff]; exact ⟨⟨h1.1, h1.1⟩, ⟨h2.1, h2.1⟩⟩
  have hmax : max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) ≤ (K : Int) * (ivAbsHi x) * SI := by
    simp only [max_le_iff]; exact ⟨⟨h1.2, h1.2⟩, ⟨h2.2, h2.2⟩⟩
  have hf_ge : -((K : Int) * (ivAbsHi x)) - 1 ≤ fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) := by
    rw [fshrS_eq_ediv]
    have hdiv := Int.le_ediv_of_mul_le hS (by nlinarith : (-((K : Int) * (ivAbsHi x)) - 1) * SI ≤ min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
    change (-((K : Int) * (ivAbsHi x)) - 1) ≤ Int.ediv _ SI at hdiv
    linarith
  have hc_le : cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) ≤ (K : Int) * (ivAbsHi x) + 1 := by
    rw [cshrS_eq_neg_ediv]
    have hdiv := Int.le_ediv_of_mul_le hS (by nlinarith : (-((K : Int) * (ivAbsHi x)) - 1) * SI ≤ -max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
    change (-((K : Int) * (ivAbsHi x)) - 1) ≤ Int.ediv _ SI at hdiv
    linarith
  have hlo_le_hi : fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) ≤
      cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) := by
    have hv := ivMul_pt_valid x hx c
    rwa [ivMul_eq_corners hx le_rfl, min4, max4] at hv
  have habs_nonneg : 0 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hnat_x : ((ivAbsHi x).natAbs : Int) = ivAbsHi x := Int.natAbs_of_nonneg habs_nonneg
  rw [ivMul_eq_corners hx le_rfl, ivAbsHi_eq]; unfold min4 max4; dsimp only
  set lo := fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
  set hi := cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
  have hmax_le : max (-lo) hi ≤ (K : Int) * (ivAbsHi x) + 1 := max_le (by linarith) hc_le
  have hmax_0 : 0 ≤ max (-lo) hi := by
    rcases le_total 0 hi with h0 | h0
    · exact h0.trans (le_max_right _ _)
    · exact (show 0 ≤ -lo by linarith).trans (le_max_left _ _)
  have hnat_m : ((max (-lo) hi).natAbs : Int) = max (-lo) hi := Int.natAbs_of_nonneg hmax_0
  have hZ : ((max (-lo) hi).natAbs : Int) ≤ ((K * (ivAbsHi x).natAbs + 1 : Nat) : Int) := by
    rw [hnat_m, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hnat_x]; exact hmax_le
  exact Nat.cast_le.mp hZ

private theorem listIvAdd_valid : ∀ (xs ys : List Iv),
    (∀ x ∈ xs, x.1 ≤ x.2) → (∀ y ∈ ys, y.1 ≤ y.2) →
    ∀ z ∈ listIvAdd xs ys, z.1 ≤ z.2 := by
  intro xs; induction xs with
  | nil => intro ys _ hy z hz; exact hy z hz
  | cons x xs ih =>
    intro ys hx hy z hz
    cases ys with
    | nil => exact hx z hz
    | cons y ys =>
      simp only [listIvAdd, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have h1 := hx x (by simp); have h2 := hy y (by simp); rw [ivAdd_eq]; dsimp only; omega
      · exact ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb])) z hz

private theorem polyShiftStep_valid (mP hP ci : Int) (b : List Iv) (hb : ∀ x ∈ b, x.1 ≤ x.2) :
    ∀ z ∈ polyShiftStep mP hP ci b, z.1 ≤ z.2 := by
  have hM : ∀ x ∈ b.map (fun br => ivMul br (mP, mP)), x.1 ≤ x.2 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) mP
  have hH : ∀ x ∈ ivZero :: b.map (fun br => ivMul br (hP, hP)), x.1 ≤ x.2 := by
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) hP
  have hS := listIvAdd_valid _ _ hM hH
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun br => ivMul br (mP, mP)) (ivZero :: b.map fun br => ivMul br (hP, hP)) with
  | nil => intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact le_rfl
  | cons s0 rest =>
    rw [h] at hS
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · have hs0 := hS s0 (by simp); rw [ivAdd_eq]; dsimp only; omega
    · exact hS z (by simp [hz])

private theorem sumIvAbs_listIvAdd : ∀ (xs ys : List Iv),
    (∀ x ∈ xs, x.1 ≤ x.2) → (∀ y ∈ ys, y.1 ≤ y.2) →
    sumIvAbs (listIvAdd xs ys) ≤ sumIvAbs xs + sumIvAbs ys := by
  intro xs; induction xs with
  | nil => intro ys _ _; simp [listIvAdd, sumIvAbs]
  | cons x xs ih =>
    intro ys hx hy
    cases ys with
    | nil => simp [listIvAdd, sumIvAbs]
    | cons y ys =>
      simp only [listIvAdd, sumIvAbs_cons]
      have h1 := ivAbsHi_ivAdd (hx x (by simp)) (hy y (by simp))
      have h2 := ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb]))
      omega

private theorem sumIvAbs_map_mul {c : Int} {K : Nat} (hc : c.natAbs ≤ K * S) :
    ∀ (xs : List Iv), (∀ x ∈ xs, x.1 ≤ x.2) →
    sumIvAbs (xs.map fun x => ivMul x (c, c)) ≤ K * sumIvAbs xs + xs.length := by
  intro xs; induction xs with
  | nil => intro _; simp [sumIvAbs]
  | cons x xs ih =>
    intro hx
    simp only [List.map_cons, List.length_cons, sumIvAbs_cons]
    have h1 := ivAbsHi_ivMul_pt (hx x (by simp)) hc
    have h2 := ih (fun a ha => hx a (by simp [ha]))
    rw [Nat.mul_add]; omega

private theorem sumIvAbs_polyShiftStep {mP hP : Int} (hm : mP.natAbs ≤ 8 * S) (hh : hP.natAbs ≤ 4 * S)
    (ci : Int) (b : List Iv) (hb : ∀ x ∈ b, x.1 ≤ x.2) :
    sumIvAbs (polyShiftStep mP hP ci b) ≤ 12 * sumIvAbs b + 2 * b.length + ci.natAbs * S := by
  have hM : ∀ x ∈ b.map (fun br => ivMul br (mP, mP)), x.1 ≤ x.2 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) mP
  have hH : ∀ x ∈ ivZero :: b.map (fun br => ivMul br (hP, hP)), x.1 ≤ x.2 := by
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) hP
  have h1 := sumIvAbs_listIvAdd _ _ hM hH
  have h2 := sumIvAbs_map_mul hm b hb
  have h3 := sumIvAbs_map_mul hh b hb
  have hz : sumIvAbs (ivZero :: b.map fun x => ivMul x (hP, hP)) = sumIvAbs (b.map fun x => ivMul x (hP, hP)) := by
    rw [sumIvAbs_cons, ivAbsHi_eq]; simp [ivZero]
  rw [hz] at h1
  have hc_eq : (ivAbsHi (ci * SI, ci * SI)).natAbs = ci.natAbs * S := by
    rw [ivAbsHi_pt, Int.natAbs_mul]; rfl
  have hS := listIvAdd_valid _ _ hM hH
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) with
  | nil =>
    rw [sumIvAbs_cons, hc_eq]; simp [sumIvAbs]
  | cons s0 rest =>
    rw [h] at hS
    rw [h, sumIvAbs_cons] at h1
    rw [sumIvAbs_cons]
    have ha := ivAbsHi_ivAdd (x := s0) (y := (ci * SI, ci * SI)) (hS s0 (by simp)) le_rfl
    omega

private def shiftBound : Nat → Nat
  | 0 => 16777215 * S
  | k + 1 => 12 * shiftBound k + 2 * (k + 1) + 16777215 * S

private theorem shiftBound_mono : ∀ {a b : Nat}, a ≤ b → shiftBound a ≤ shiftBound b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    change shiftBound a ≤ 12 * shiftBound m + 2 * (m + 1) + 16777215 * S
    omega

private theorem shiftBound_le : ∀ k, k ≤ 20 → shiftBound k ≤ 16 ^ (k + 6) * S := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold shiftBound
    exact Nat.mul_le_mul_right S (by decide : 16777215 ≤ 16 ^ 6)
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2k : 2 * (k + 1) ≤ S :=
      le_trans (by omega : 2 * (k + 1) ≤ 2 ^ 10)
        (show 2 ^ 10 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10 ≤ 100))
    have hcap : 16777216 ≤ 4 * 16 ^ (k + 6) :=
      le_trans (by decide : 16777216 ≤ 4 * 16 ^ 6)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : 6 ≤ k + 6)))
    have htail : 2 * (k + 1) + 16777215 * S ≤ 4 * 16 ^ (k + 6) * S := by
      calc 2 * (k + 1) + 16777215 * S
          ≤ S + 16777215 * S := Nat.add_le_add_right h2k _
        _ = 16777216 * S := by ring
        _ ≤ 4 * 16 ^ (k + 6) * S := Nat.mul_le_mul_right S hcap
    change 12 * shiftBound k + 2 * (k + 1) + 16777215 * S ≤ 16 ^ (k + 1 + 6) * S
    calc 12 * shiftBound k + 2 * (k + 1) + 16777215 * S
        ≤ 12 * (16 ^ (k + 6) * S) + 4 * 16 ^ (k + 6) * S := by omega
      _ = 16 ^ (k + 1 + 6) * S := by rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.pow_succ]; ring

private theorem shiftBound_max_lt : shiftBound 20 + 1 < S * 2 ^ 128 := by
  have hm := shiftBound_le 20 le_rfl
  have hpowEq : 16 ^ (26) = 2 ^ 104 := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  have hpow : 2 ^ 104 + 1 < 2 ^ 128 := by
    have hpos : 1 ≤ 2 ^ 104 := Nat.one_le_pow 104 2 (by decide : 0 < 2)
    have hlt : 2 ^ 104 + 1 ≤ 2 ^ 105 := by
      rw [show (105 : Nat) = 104 + 1 by rfl, Nat.pow_succ]; omega
    exact lt_of_le_of_lt hlt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 105 < 128))
  have hSpos : 1 ≤ S := Nat.succ_le_of_lt S_pos
  calc shiftBound 20 + 1
      ≤ 16 ^ (26) * S + 1 := Nat.add_le_add_right hm 1
    _ ≤ 2 ^ 104 * S + S := by rw [hpowEq]; exact Nat.add_le_add_left hSpos _
    _ = (2 ^ 104 + 1) * S := by ring
    _ < 2 ^ 128 * S := Nat.mul_lt_mul_of_pos_right hpow S_pos
    _ = S * 2 ^ 128 := Nat.mul_comm _ _

private theorem polyShiftStep_len (mP hP ci : Int) (b : List Iv) :
    (polyShiftStep mP hP ci b).length = b.length + 1 := by
  have hlistAdd_len : ∀ (xs ys : List Iv), ys.length = xs.length + 1 → (listIvAdd xs ys).length = xs.length + 1 := by
    intro xs; induction xs with
    | nil => intro ys hy; simp [listIvAdd, hy]
    | cons x xs ih =>
      intro ys hy; cases ys with
      | nil => simp at hy
      | cons y ys => simp [listIvAdd, ih ys (Nat.succ.inj hy)]
  have hsum : (listIvAdd (b.map fun x => ivMul x (mP, mP))
      (ivZero :: b.map fun x => ivMul x (hP, hP))).length = b.length + 1 := by
    simpa using hlistAdd_len (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) (by simp)
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) with
  | nil => rw [h] at hsum; simp at hsum
  | cons s0 rest => rw [h] at hsum; simpa using hsum

theorem certPolys_hlogAll :
    ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < certPolys.length,
        (polyShift (certPolys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
  intro m h hm hhPos hhLe i hi
  have hhNat : h.natAbs ≤ 4 * S := by
    have hSI : SI = (S : Int) := rfl
    have hnat : (h.natAbs : Int) = h := Int.natAbs_of_nonneg hhPos.le
    exact Nat.cast_le (α := Int).mp (by rw [hnat, Nat.cast_mul, Nat.cast_ofNat, ← hSI]; exact hhLe)
  have hchk := List.all_eq_true.mp certPolys_match_check ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_, hlenPos⟩, hlenLe⟩, hall⟩ := hchk
  change sumIvAbs (polyShift (certPolys.getD i ([], ivZero)).1 m h) + 1 < S * 2 ^ 128
  cases hcs : (certPolys.getD i ([], ivZero)).1 with
  | nil => rw [hcs] at hlenPos; simp at hlenPos
  | cons c0 rest =>
    rw [hcs] at hlenLe hall
    simp only [List.length_cons] at hlenLe
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hfold : ∀ (cs : List Int) (b : List Iv) (k : Nat),
        b.length = k + 1 → (∀ x ∈ b, x.1 ≤ x.2) → sumIvAbs b ≤ shiftBound k →
        cs.all (fun c => decide (c.natAbs ≤ 16777215)) = true →
        sumIvAbs (cs.foldl (fun a ci => polyShiftStep m h ci a) b) ≤ shiftBound (k + cs.length) := by
      intro cs; induction cs with
      | nil => intro b k _ _ hb _; simpa using hb
      | cons ci cs ih =>
        intro b k hbl hbv hb hca
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hca
        have hstep := sumIvAbs_polyShiftStep hm hhNat ci b hbv
        have hciS : ci.natAbs * S ≤ 16777215 * S := Nat.mul_le_mul_right S hca.1
        have hsb : sumIvAbs (polyShiftStep m h ci b) ≤ shiftBound (k + 1) := by
          unfold shiftBound; omega
        have hrec := ih (polyShiftStep m h ci b) (k + 1) (by rw [polyShiftStep_len, hbl])
          (polyShiftStep_valid m h ci b hbv) hsb hca.2
        simpa [List.length_cons, show k + 1 + cs.length = k + (cs.length + 1) by omega] using hrec
    have hb0 : sumIvAbs [(c0 * SI, c0 * SI)] ≤ shiftBound 0 := by
      rw [sumIvAbs_cons, ivAbsHi_pt, Int.natAbs_mul]
      change c0.natAbs * S + 0 ≤ 16777215 * S
      rw [Nat.add_zero]; exact Nat.mul_le_mul_right S hall.1
    have hbv0 : ∀ x ∈ [(c0 * SI, c0 * SI)], x.1 ≤ x.2 := by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
    have hres := hfold rest [(c0 * SI, c0 * SI)] 0 rfl hbv0 hb0 hall.2
    have hleMax := hres.trans (shiftBound_mono (by omega : 0 + rest.length ≤ 20))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hleMax 1) shiftBound_max_lt

end Trace86.Cert

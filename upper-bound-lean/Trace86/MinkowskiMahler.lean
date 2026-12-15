module

public import Mathlib
public import Trace86.ApproxPoly

@[expose] public section


open Polynomial MeasureTheory Set Filter Topology Matrix BigOperators Function
open scoped Pointwise
open AuxCommon

namespace Trace86


private lemma volume_le_one_of_disjoint_int_translates {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_meas : MeasurableSet S)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, (∀ i, ∃ k : ℤ, x i - y i = k) → x = y) :
    volume S ≤ 1 := by
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)
  let piece : (Fin d → ℤ) → Set (Fin d → ℝ) := fun k =>
    (fun x i => x i - (k i : ℝ)) '' (S ∩ (fun x i => x i + (k i : ℝ)) '' box)
  have hpiece_sub : ∀ k, piece k ⊆ box := by
    intro k y hy
    rcases hy with ⟨x, ⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
    simpa [box] using hu
  have hpiece_meas : ∀ k, MeasurableSet (piece k) := by
    intro k
    have hshift_meas : MeasurableSet ((fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
      have heq : (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box =
          Set.pi Set.univ (fun i => Set.Ico (k i : ℝ) ((k i : ℝ) + 1)) := by
        ext x; simp only [Set.mem_image, box, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left]
        constructor
        · rintro ⟨u, hu, rfl⟩ i; exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
        · intro hx; refine ⟨fun i => x i - (k i : ℝ), fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, ?_⟩
          ext i; ring
      rw [heq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hpre : piece k = (fun y : Fin d → ℝ => fun i => y i + (k i : ℝ)) ⁻¹'
        (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
      ext y; simp only [piece, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; convert hx using 1; ext i; ring
      · intro hy; refine ⟨fun i => y i + (k i : ℝ), hy, by ext i; ring⟩
    rw [hpre]
    exact (hS_meas.inter hshift_meas).preimage (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const)
  have hpiece_disj : Pairwise (Disjoint on piece) := by
    intro k1 k2 hne
    change Disjoint (piece k1) (piece k2)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases hy1 with ⟨x1, ⟨hx1S, _⟩, rfl⟩
    rcases hy2 with ⟨x2, ⟨hx2S, _⟩, hy2eq⟩
    have hsub : ∀ i, x1 i - x2 i = ((k1 i - k2 i : ℤ) : ℝ) := by
      intro i
      have hi := congrFun hy2eq i
      push_cast; linarith
    have hx_eq : x1 = x2 := hdiff x1 hx1S x2 hx2S fun i => ⟨k1 i - k2 i, hsub i⟩
    apply hne; ext i
    have hi := hsub i
    rw [hx_eq, sub_self] at hi
    have h0 : k1 i - k2 i = 0 := Int.cast_injective (α := ℝ) (by simpa using hi.symm)
    omega
  have hpiece_vol : ∀ k, volume (piece k) = volume (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
    intro k
    have heq : piece k = (fun x : Fin d → ℝ => x + (fun i => -(k i : ℝ))) ''
        (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
      ext y; simp only [piece, Set.mem_image]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, by ext i; simp [sub_eq_add_neg]⟩
    rw [heq, Set.image_add_right, measure_preimage_add_right]
  have hS_union : S = ⋃ k : Fin d → ℤ, S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, box, Set.mem_pi, Set.mem_univ,
      Set.mem_Ico, forall_true_left]
    constructor
    · intro hxS
      refine ⟨fun i => ⌊x i⌋, hxS, fun i => x i - (⌊x i⌋ : ℝ), fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      ext i; ring
    · rintro ⟨_, hxS, _⟩; exact hxS
  have hS_vol : volume S = ∑' k : Fin d → ℤ, volume (piece k) := by
    have hdisj0 : Pairwise (Disjoint on fun k : Fin d → ℤ =>
        S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
      intro k1 k2 hne
      change Disjoint (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k1 i : ℝ)) '' box)
        (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k2 i : ℝ)) '' box)
      rw [Set.disjoint_left]
      rintro x ⟨_, ⟨u1, hu1, rfl⟩⟩ ⟨_, ⟨u2, hu2, heq⟩⟩
      apply hne; ext i
      have hi := congrFun heq i
      have h1 := hu1 i (Set.mem_univ i)
      have h2 := hu2 i (Set.mem_univ i)
      dsimp only at hi h1 h2
      have hdiff_lt : |(k1 i : ℝ) - (k2 i : ℝ)| < 1 := by
        rw [abs_lt]; exact ⟨by linarith [h2.1, h1.2, hi], by linarith [h1.1, h2.2, hi]⟩
      have hcast : ((|k1 i - k2 i| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hdiff_lt
      have habs0 : |k1 i - k2 i| = 0 := by
        have : |k1 i - k2 i| < 1 := by exact_mod_cast hcast
        have : 0 ≤ |k1 i - k2 i| := abs_nonneg _
        omega
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    have hmeas0 : ∀ k : Fin d → ℤ, MeasurableSet (S ∩ (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box) := by
      intro k
      have heq : (fun x : Fin d → ℝ => fun i => x i + (k i : ℝ)) '' box =
          Set.pi Set.univ (fun i => Set.Ico (k i : ℝ) ((k i : ℝ) + 1)) := by
        ext x; simp only [Set.mem_image, box, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left]
        constructor
        · rintro ⟨u, hu, rfl⟩ i; exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
        · intro hx; refine ⟨fun i => x i - (k i : ℝ), fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, ?_⟩
          ext i; ring
      rw [heq]; exact hS_meas.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    conv_lhs => rw [hS_union]
    rw [measure_iUnion hdisj0 hmeas0]
    congr 1; ext k; exact (hpiece_vol k).symm
  rw [hS_vol, ← measure_iUnion hpiece_disj hpiece_meas]
  calc volume (⋃ k : Fin d → ℤ, piece k)
      ≤ volume box := measure_mono (Set.iUnion_subset hpiece_sub)
    _ = 1 := by simp [box, Real.volume_pi_Ico]

private lemma centroid_mem_of_open_convex_bounded {m : ℕ} {U : Set (Fin m → ℝ)}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty) :
    ((volume U).toReal)⁻¹ • (∫ w in U, w) ∈ U := by
  have hvol_pos : 0 < volume U := hopen.measure_pos volume hne
  have hvol_lt_top : volume U < ⊤ := hbdd.measure_lt_top
  have hvolR_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  let c : Fin m → ℝ := ((volume U).toReal)⁻¹ • (∫ w in U, w)
  by_contra hc_not
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv hopen hc_not
  have hint_id : IntegrableOn id U volume :=
    (continuous_id.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hf_int : ∫ w in U, f w = f (∫ w in U, w) := f.integral_comp_comm hint_id
  have hf_int_on : IntegrableOn (fun w => f w) U volume := f.integrable_comp hint_id
  have hf_c : f c = ((volume U).toReal)⁻¹ * ∫ w in U, f w := by
    simp only [c, map_smul, smul_eq_mul, hf_int]
  have hpos_int : 0 < ∫ w in U, (f c - f w) := by
    have hsub_int : IntegrableOn (fun w => f c - f w) U volume :=
      (integrableOn_const (hs := hvol_lt_top.ne) (hC := by simp)).sub hf_int_on
    have hnonneg : ∀ w ∈ U, 0 ≤ f c - f w := fun w hw => sub_nonneg.mpr (hsep w hw).le
    have hne0 : ∫ w in U, (f c - f w) ≠ 0 := by
      intro h0
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hopen.measurableSet hnonneg)
        hsub_int).mp h0
      have hpos_set : volume {w ∈ U | f c - f w = 0} = 0 := by
        have hempty : {w ∈ U | f c - f w = 0} = ∅ := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hw; exact (sub_pos.mpr (hsep w hw)).ne'
        rw [hempty, measure_empty]
      have hU_eq : volume U = 0 := by
        have hsub : U ⊆ {w ∈ U | f c - f w = 0} ∪ {w ∈ U | f c - f w ≠ 0} := fun w hw => by
          by_cases h : f c - f w = 0; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩
        have hzero2 : volume {w ∈ U | f c - f w ≠ 0} = 0 := by
          rw [Filter.EventuallyEq, ae_restrict_iff' hopen.measurableSet] at hae
          exact measure_mono_null (fun w hw => fun h => hw.2 (h hw.1)) hae
        exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hpos_set, hzero2]; simp))) bot_le
      exact hvol_pos.ne' hU_eq
    exact lt_of_le_of_ne (setIntegral_nonneg hopen.measurableSet hnonneg) hne0.symm
  have hval0 : ∫ w in U, (f c - f w) = 0 := by
    rw [integral_sub (integrableOn_const (hs := hvol_lt_top.ne) (hC := by simp)) hf_int_on,
      setIntegral_const, smul_eq_mul, Measure.real_def, hf_c,
      mul_inv_cancel_left₀ hvolR_pos.ne', sub_self]
  linarith

private lemma davenport_compress_step {d k : ℕ} (hk : k ≤ d) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    {S : Set (Fin d → ℝ)} (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hS_slice : ∀ z : Fin (d - k) → ℝ,
      let Uz : Set (Fin k → ℝ) := {w | (fun i : Fin d =>
        if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) ∈ S}
      IsOpen Uz ∧ Convex ℝ Uz) :
    ∃ S' : Set (Fin d → ℝ),
      S' ⊆ S ∧ MeasurableSet S' ∧ Bornology.IsBounded S' ∧
      volume S' = ENNReal.ofReal (θ ^ k) * volume S ∧
      (∀ z : Fin (d - k) → ℝ,
        let Uz' : Set (Fin k → ℝ) := {w | (fun i : Fin d =>
          if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) ∈ S'}
        IsOpen Uz' ∧ Convex ℝ Uz') ∧
      (∀ p ∈ S', ∀ q ∈ S', (∀ i : Fin d, k ≤ i.val → p i = q i) →
        ∃ a ∈ S, ∃ b ∈ S, (∀ i : Fin d, k ≤ i.val → a i = b i ∧ a i = p i) ∧
          p - q = θ • (a - b)) := by
  let split : (Fin d → ℝ) → (Fin k → ℝ) × (Fin (d - k) → ℝ) := fun x =>
    (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨k + j.val, by omega⟩)
  let join : (Fin k → ℝ) × (Fin (d - k) → ℝ) → (Fin d → ℝ) := fun ⟨w, z⟩ i =>
    if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩
  have hjoin_split : ∀ x, join (split x) = x := by
    intro x; ext i; simp only [join, split]; split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; omega)
  have hsplit_join : ∀ p, split (join p) = p := by
    rintro ⟨w, z⟩; apply Prod.ext <;> ext i
    · simp [split, join, i.is_lt]
    · simp only [split, join, show ¬ (k + i.val < k) by omega, dite_false]
      congr 1; exact Fin.ext (by dsimp only; omega)
  let e : (Fin k → ℝ) × (Fin (d - k) → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := join
      invFun := split
      left_inv := hsplit_join
      right_inv := hjoin_split
      measurable_toFun := measurable_pi_iff.mpr fun i => by
        change Measurable fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => join p i
        by_cases h : i.val < k
        · have heq : (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => join p i) = fun p => p.1 ⟨i.val, h⟩ := by
            ext ⟨w, z⟩; simp only [join, h, dite_true]
          rw [heq]; exact (measurable_pi_apply _).comp measurable_fst
        · have heq : (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => join p i) = fun p => p.2 ⟨i.val - k, by omega⟩ := by
            ext ⟨w, z⟩; simp only [join, h, dite_false]
          rw [heq]; exact (measurable_pi_apply _).comp measurable_snd
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
        (measurable_pi_iff.mpr fun j => measurable_pi_apply _) }
  have he_mp : MeasurePreserving e (volume.prod volume) volume := by
    let p : Fin d → Prop := fun i => i.val < k
    have : DecidablePred p := inferInstance
    let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p
    let f1 : {i : Fin d // p i} ≃ Fin k :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.val, hi⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, i.is_lt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let f2 : {i : Fin d // ¬ p i} ≃ Fin (d - k) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.val - k, by omega⟩
        invFun := fun j => ⟨⟨k + j.val, by omega⟩, by simp [p]⟩
        left_inv := fun ⟨⟨v, hv⟩, hni⟩ => Subtype.ext (Fin.ext (by dsimp only [p] at hni ⊢; omega))
        right_inv := fun ⟨v, hv⟩ => Fin.ext (by simp) }
    have hmp1 := (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p).symm
    have hmp2 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) f1).symm
    have hmp3 := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (d - k) => ℝ) f2).symm
    have hcomp := hmp1.comp (hmp2.prod hmp3)
    convert hcomp using 1
    ext ⟨w, z⟩ i
    simp [e, join, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft', f1, f2, p]
  let Sp : Set ((Fin k → ℝ) × (Fin (d - k) → ℝ)) := e ⁻¹' S
  have hSp_meas : MeasurableSet Sp := hS_meas.preimage e.measurable
  let volZ : (Fin (d - k) → ℝ) → ℝ := fun z =>
    (∫⁻ w : Fin k → ℝ, Sp.indicator 1 (w, z)).toReal
  let cZ : (Fin (d - k) → ℝ) → (Fin k → ℝ) := fun z i =>
    (volZ z)⁻¹ * ∫ w : Fin k → ℝ, Sp.indicator (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => p.1 i) (w, z)
  have hvolZ_meas : Measurable volZ := by
    have hind : Measurable (Sp.indicator (1 : (Fin k → ℝ) × (Fin (d - k) → ℝ) → ENNReal)) :=
      measurable_const.indicator hSp_meas
    exact (Measurable.lintegral_prod_left
      (f := fun (w : Fin k → ℝ) (z : Fin (d - k) → ℝ) =>
        Sp.indicator (1 : (Fin k → ℝ) × (Fin (d - k) → ℝ) → ENNReal) (w, z)) hind).ennreal_toReal
  have hcZ_meas : Measurable cZ := by
    refine measurable_pi_iff.mpr fun i => hvolZ_meas.inv.mul ?_
    have hind : StronglyMeasurable (Sp.indicator (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => p.1 i)) :=
      (((continuous_apply i).comp continuous_fst).stronglyMeasurable).indicator hSp_meas
    exact hind.integral_prod_left'.measurable
  have hUz_bdd : ∀ z : Fin (d - k) → ℝ, Bornology.IsBounded {w : Fin k → ℝ | (w, z) ∈ Sp} := by
    intro z
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun w hw => ?_⟩
    have h1 := hR hw
    have hR_nn : 0 ≤ R := (norm_nonneg (e (w, z))).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn] at h1 ⊢
    intro i
    have hi := h1 ⟨i.val, by omega⟩
    simpa [e, join, i.is_lt] using hi
  have hvolZ_eq : ∀ z, volZ z = (volume {w : Fin k → ℝ | (w, z) ∈ Sp}).toReal := by
    intro z; unfold volZ
    have hUz_meas : MeasurableSet {w : Fin k → ℝ | (w, z) ∈ Sp} := (hS_slice z).1.measurableSet
    have heq : (fun w => Sp.indicator (1 : (Fin k → ℝ) × (Fin (d - k) → ℝ) → ENNReal) (w, z)) =
        Set.indicator {w : Fin k → ℝ | (w, z) ∈ Sp} (1 : (Fin k → ℝ) → ENNReal) := by
      ext w; by_cases h : (w, z) ∈ Sp <;> simp [h]
    rw [heq, lintegral_indicator_one hUz_meas]
  have hcZ_eq : ∀ z, cZ z = (volZ z)⁻¹ • (∫ w in {w : Fin k → ℝ | (w, z) ∈ Sp}, w) := by
    intro z; ext i
    simp only [cZ, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hUz_meas : MeasurableSet {w : Fin k → ℝ | (w, z) ∈ Sp} := (hS_slice z).1.measurableSet
    have heq : (fun w => Sp.indicator (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) => p.1 i) (w, z)) =
        Set.indicator {w : Fin k → ℝ | (w, z) ∈ Sp} (fun w => w i) := by
      ext w; by_cases h : (w, z) ∈ Sp <;> simp [h]
    rw [heq, integral_indicator hUz_meas]
    have hint : IntegrableOn id {w : Fin k → ℝ | (w, z) ∈ Sp} volume :=
      (continuous_id.continuousOn.integrableOn_compact (hUz_bdd z).isCompact_closure).mono_set subset_closure
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).integral_comp_comm hint
  let uncomp : (Fin k → ℝ) × (Fin (d - k) → ℝ) → (Fin k → ℝ) × (Fin (d - k) → ℝ) := fun ⟨w, z⟩ =>
    (cZ z + θ⁻¹ • (w - cZ z), z)
  have huncomp_meas : Measurable uncomp :=
    Measurable.prodMk
      ((hcZ_meas.comp measurable_snd).add ((measurable_fst.sub (hcZ_meas.comp measurable_snd)).const_smul θ⁻¹))
      measurable_snd
  let Sp' : Set ((Fin k → ℝ) × (Fin (d - k) → ℝ)) := uncomp ⁻¹' Sp
  let S' : Set (Fin d → ℝ) := e.symm ⁻¹' Sp'
  have hSp'_meas : MeasurableSet Sp' := hSp_meas.preimage huncomp_meas
  have hS'_meas : MeasurableSet S' := hSp'_meas.preimage e.symm.measurable
  have hslice_eq : ∀ z : Fin (d - k) → ℝ,
      {w : Fin k → ℝ | (w, z) ∈ Sp'} =
        (fun a : Fin k → ℝ => (1 - θ) • cZ z + θ • a) '' {w : Fin k → ℝ | (w, z) ∈ Sp} := by
    intro z; ext w
    simp only [Set.mem_ofPred_eq, Sp', Set.mem_preimage, uncomp, Set.mem_image]
    constructor
    · intro hw
      refine ⟨cZ z + θ⁻¹ • (w - cZ z), hw, ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hθ_pos.ne']; ring
    · rintro ⟨a, ha, rfl⟩
      convert ha using 1
      refine Prod.ext ?_ rfl
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hθ_pos.ne']; ring
  have hS'_sub : S' ⊆ S := by
    intro x hx
    set w := (e.symm x).1
    set z := (e.symm x).2
    have hw_mem : w ∈ {w : Fin k → ℝ | (w, z) ∈ Sp'} := hx
    rw [hslice_eq z] at hw_mem
    rcases hw_mem with ⟨a, ha, hw_eq⟩
    have hc_mem : cZ z ∈ {w : Fin k → ℝ | (w, z) ∈ Sp} := by
      rw [hcZ_eq z, hvolZ_eq z]
      exact centroid_mem_of_open_convex_bounded (hS_slice z).1 (hS_slice z).2 (hUz_bdd z) ⟨a, ha⟩
    have hmem : w ∈ {w : Fin k → ℝ | (w, z) ∈ Sp} :=
      hw_eq ▸ (hS_slice z).2 hc_mem ha (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
    exact (e.apply_symm_apply x) ▸ hmem
  have hvol_eq : volume S' = ENNReal.ofReal (θ ^ k) * volume S := by
    have hS'_vol : volume S' = (volume.prod volume) Sp' := by
      have h1 : e ⁻¹' S' = Sp' := by ext p; simp [S']
      rw [← he_mp.measure_preimage hS'_meas.nullMeasurableSet, h1]
    have hS_vol : volume S = (volume.prod volume) Sp := by
      rw [← he_mp.measure_preimage hS_meas.nullMeasurableSet]
    rw [hS'_vol, hS_vol, Measure.prod_apply_symm hSp'_meas, Measure.prod_apply_symm hSp_meas,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hSp_meas)]
    refine lintegral_congr fun z => ?_
    change volume {w : Fin k → ℝ | (w, z) ∈ Sp'} = ENNReal.ofReal (θ ^ k) * volume {w : Fin k → ℝ | (w, z) ∈ Sp}
    rw [hslice_eq z]
    have himg : (fun a : Fin k → ℝ => (1 - θ) • cZ z + θ • a) '' {w : Fin k → ℝ | (w, z) ∈ Sp} =
        ((fun a => a + (1 - θ) • cZ z) ∘ (fun a => θ • a)) '' {w : Fin k → ℝ | (w, z) ∈ Sp} := by
      ext y; simp [add_comm]
    rw [himg, Set.image_comp, Set.image_add_right, measure_preimage_add_right]
    change volume (θ • {w : Fin k → ℝ | (w, z) ∈ Sp}) = ENNReal.ofReal (θ ^ k) * volume {w : Fin k → ℝ | (w, z) ∈ Sp}
    rw [Measure.addHaar_smul_of_nonneg volume hθ_pos.le]
    simp
  refine ⟨S', hS'_sub, hS'_meas, hS_bdd.subset hS'_sub, hvol_eq, ?_, ?_⟩
  · intro z
    have heq : {w : Fin k → ℝ | join (w, z) ∈ S'} = {w : Fin k → ℝ | (w, z) ∈ Sp'} := by
      ext w; simp [S', e, hsplit_join]
    rw [heq, hslice_eq z]
    let hhom : Homeomorph (Fin k → ℝ) (Fin k → ℝ) :=
      { toFun := fun a => (1 - θ) • cZ z + θ • a
        invFun := fun w => θ⁻¹ • (w - (1 - θ) • cZ z)
        left_inv := fun a => by ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; field_simp [hθ_pos.ne']; ring
        right_inv := fun w => by ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; field_simp [hθ_pos.ne']; ring
        continuous_toFun := continuous_const.add (Continuous.const_smul (continuous_id (X := Fin k → ℝ)) θ)
        continuous_invFun := Continuous.const_smul ((continuous_id (X := Fin k → ℝ)).sub continuous_const) θ⁻¹ }
    constructor
    · exact hhom.isOpenMap {w : Fin k → ℝ | (w, z) ∈ Sp} (hS_slice z).1
    · exact (hS_slice z).2.affine_image
        { toFun := fun a => (1 - θ) • cZ z + θ • a
          linear := θ • LinearMap.id
          map_vadd' := fun p v => by simp [vadd_eq_add, smul_add]; abel }
  · intro p hp q hq htail
    set wp := (e.symm p).1; set zp := (e.symm p).2
    set wq := (e.symm q).1; set zq := (e.symm q).2
    have hzeq : zp = zq := by
      ext j; exact htail ⟨k + j.val, by omega⟩ (by simp)
    have hwp : wp ∈ {w : Fin k → ℝ | (w, zp) ∈ Sp'} := hp
    have hwq : wq ∈ {w : Fin k → ℝ | (w, zp) ∈ Sp'} := hzeq ▸ hq
    rw [hslice_eq zp] at hwp hwq
    rcases hwp with ⟨wa, hwa, hwp_eq⟩
    rcases hwq with ⟨wb, hwb, hwq_eq⟩
    refine ⟨e (wa, zp), hwa, e (wb, zp), hwb, fun i hi => ?_, ?_⟩
    · have hnot : ¬ i.val < k := not_lt.mpr hi
      have hpi : p i = zp ⟨i.val - k, by omega⟩ :=
        congrArg p (Fin.ext (by dsimp only; omega))
      simp [e, join, hnot, hpi]
    · ext i
      by_cases hi : i.val < k
      · have hpi : p i = wp ⟨i.val, hi⟩ := rfl
        have hqi : q i = wq ⟨i.val, hi⟩ := rfl
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpi, hqi, e, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, join, hi, dite_true, ← hwp_eq, ← hwq_eq, Pi.add_apply]
        ring
      · have hpi : p i = zp ⟨i.val - k, by omega⟩ :=
          congrArg p (Fin.ext (by dsimp only; omega))
        have hqi : q i = zp ⟨i.val - k, by omega⟩ := by
          rw [← htail i (not_lt.mp hi), hpi]
        simp [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, join, hi, hpi, hqi]

theorem minkowski_second_theorem {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : IsUnit M.det) :
    ∃ (v : Fin d → (Fin d → ℤ)),
      LinearIndependent ℝ (fun k : Fin d => (fun i => (v k i : ℝ))) ∧
      (∏ k : Fin d, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun i : Fin d => |M.mulVec (fun j => (v k j : ℝ)) i|)) ≤ |M.det| := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let nrm : (Fin d → ℝ) → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => |M.mulVec x i|)
  have hnrm_pos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < nrm x := by
    intro x hx
    have hMx_ne : M.mulVec x ≠ 0 := by
      intro h0; apply hx
      have h1 := congrArg (Matrix.mulVec M⁻¹) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    obtain ⟨i, hi⟩ : ∃ i, M.mulVec x i ≠ 0 := Function.ne_iff.mp hMx_ne
    exact (abs_pos.mpr hi).trans_le (Finset.le_sup' (fun j => |M.mulVec x j|) (Finset.mem_univ i))
  have hnrm_fin : ∀ R : ℝ, {z : Fin d → ℤ | nrm (fun i => (z i : ℝ)) ≤ R}.Finite := by
    intro R
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : Fin d, |M⁻¹ i j|) * max R 0
    have hsub : {z : Fin d → ℤ | nrm (fun i => (z i : ℝ)) ≤ R} ⊆
        Set.pi Set.univ (fun _ => (Finset.Icc (-⌈B⌉) ⌈B⌉ : Set ℤ)) := by
      intro z hz i _
      have hz_eq : (z i : ℝ) = M⁻¹.mulVec (M.mulVec (fun j => (z j : ℝ))) i := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      have habs : |(z i : ℝ)| ≤ B := by
        rw [hz_eq, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin d, M⁻¹ i j * M.mulVec (fun r => (z r : ℝ)) j|
            ≤ ∑ j : Fin d, |M⁻¹ i j| * |M.mulVec (fun r => (z r : ℝ)) j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
          _ ≤ ∑ j : Fin d, |M⁻¹ i j| * max R 0 := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact ((Finset.le_sup' (fun r => |M.mulVec (fun s => (z s : ℝ)) r|) (Finset.mem_univ j)).trans hz).trans (le_max_left _ _)
          _ = (∑ j : Fin d, |M⁻¹ i j|) * max R 0 := by rw [← Finset.sum_mul]
          _ ≤ B := mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun r => ∑ j : Fin d, |M⁻¹ r j|) (Finset.mem_univ i)) (le_max_right _ _)
      rw [Finset.mem_coe, Finset.mem_Icc]
      have h1 : -(B) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ B := abs_le.mp habs
      have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
      exact ⟨by exact_mod_cast (by linarith : (-(⌈B⌉ : ℤ) : ℝ) ≤ (z i : ℝ)),
             by exact_mod_cast (by linarith : (z i : ℝ) ≤ (⌈B⌉ : ℝ))⟩
    exact (Set.Finite.pi fun _ => (Finset.Icc (-⌈B⌉) ⌈B⌉).finite_toSet).subset hsub
  have hbuild : ∀ k : ℕ, k ≤ d →
      ∃ (vk : Fin k → (Fin d → ℤ)),
        LinearIndependent ℝ (fun j : Fin k => (fun i => (vk j i : ℝ))) ∧
        (∀ j1 j2 : Fin k, j1 ≤ j2 → nrm (fun i => (vk j1 i : ℝ)) ≤ nrm (fun i => (vk j2 i : ℝ))) ∧
        (∀ j : Fin k, ∀ z : Fin d → ℤ,
          (fun i => (z i : ℝ)) ∉ Submodule.span ℝ (Set.range fun r : {r : Fin k // r < j} => (fun i => (vk r.1 i : ℝ))) →
          nrm (fun i => (vk j i : ℝ)) ≤ nrm (fun i => (z i : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, fun j => j.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨vk, hli, hmono, hmin⟩ := ih (by omega)
      let Vk : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun j : Fin k => (fun i => (vk j i : ℝ)))
      have hex_out : ∃ z0 : Fin d → ℤ, (fun i => (z0 i : ℝ)) ∉ Vk := by
        by_contra hall
        push Not at hall
        have htop : Vk = ⊤ := by
          rw [eq_top_iff]; intro x _
          have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hx]; refine Vk.sum_mem fun i _ => Vk.smul_mem (x i) ?_
          have hzi := hall (Pi.single i (1 : ℤ))
          convert hzi using 1; ext j; by_cases h : j = i <;> simp [h]
        have hfr1 : Module.finrank ℝ Vk = d := by rw [htop, finrank_top, Module.finrank_fin_fun]
        have hfr2 : Module.finrank ℝ Vk = k := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        omega
      obtain ⟨z0, hz0⟩ := hex_out
      let R0 : ℝ := nrm (fun i => (z0 i : ℝ))
      let cand : Set (Fin d → ℤ) := {z : Fin d → ℤ | (fun i => (z i : ℝ)) ∉ Vk ∧ nrm (fun i => (z i : ℝ)) ≤ R0}
      have hcand_fin : cand.Finite := (hnrm_fin R0).subset fun _ hz => hz.2
      have hcand_ne : hcand_fin.toFinset.Nonempty := ⟨z0, hcand_fin.mem_toFinset.mpr ⟨hz0, le_rfl⟩⟩
      obtain ⟨zk, hzk_mem, hzk_min⟩ := Finset.exists_min_image hcand_fin.toFinset (fun z => nrm (fun i => (z i : ℝ))) hcand_ne
      have hzk_out : (fun i => (zk i : ℝ)) ∉ Vk := (hcand_fin.mem_toFinset.mp hzk_mem).1
      have hzk_le_all : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ)) ∉ Vk → nrm (fun i => (zk i : ℝ)) ≤ nrm (fun i => (z i : ℝ)) := by
        intro z hz
        by_cases hle : nrm (fun i => (z i : ℝ)) ≤ R0
        · exact hzk_min z (hcand_fin.mem_toFinset.mpr ⟨hz, hle⟩)
        · exact (hcand_fin.mem_toFinset.mp hzk_mem).2.trans (le_of_not_ge hle)
      let vk1 : Fin (k + 1) → (Fin d → ℤ) := Fin.snoc vk zk
      refine ⟨vk1, ?_, ?_, ?_⟩
      ·
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : (∑ j : Fin k, c j.castSucc • (fun i => (vk j i : ℝ))) +
            c (Fin.last k) • (fun i => (zk i : ℝ)) = 0 := by
          rw [Fin.sum_univ_castSucc] at hc
          simpa [vk1, Fin.snoc_castSucc, Fin.snoc_last] using hc
        have hc_last : c (Fin.last k) = 0 := by
          by_contra hne
          apply hzk_out
          have heq : (fun i => (zk i : ℝ)) = (-(c (Fin.last k))⁻¹) • ∑ j : Fin k, c j.castSucc • (fun i => (vk j i : ℝ)) := by
            have h1 : c (Fin.last k) • (fun i => (zk i : ℝ)) = -(∑ j : Fin k, c j.castSucc • (fun i => (vk j i : ℝ))) :=
              eq_neg_of_add_eq_zero_right hsum
            rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [heq]; refine Vk.smul_mem _ (Vk.sum_mem fun j _ => Vk.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
        rw [hc_last, zero_smul, add_zero] at hsum
        have hc_prev := Fintype.linearIndependent_iff.mp hli (fun j => c j.castSucc) hsum
        intro j; refine Fin.lastCases hc_last hc_prev j
      · intro j1 j2
        refine Fin.lastCases ?_ (fun j2' => ?_) j2 <;> refine Fin.lastCases ?_ (fun j1' => ?_) j1 <;> intro hj
        · exact le_rfl
        · simp only [vk1, Fin.snoc_castSucc, Fin.snoc_last]
          apply hmin j1' zk
          intro hmem; apply hzk_out
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨⟨r, _⟩, rfl⟩; exact ⟨r, rfl⟩
        · exact absurd hj (not_le.mpr (Fin.castSucc_lt_last j2'))
        · simp only [vk1, Fin.snoc_castSucc]
          exact hmono j1' j2' (Fin.castSucc_le_castSucc_iff.mp hj)
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro z hz
        · simp only [vk1, Fin.snoc_last]
          apply hzk_le_all z
          intro hmem; apply hz
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨r, rfl⟩; exact ⟨⟨r.castSucc, Fin.castSucc_lt_last r⟩, by simp [vk1]⟩
        · simp only [vk1, Fin.snoc_castSucc]
          apply hmin j' z
          intro hmem; apply hz
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨⟨r, hr⟩, rfl⟩; exact ⟨⟨r.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hr⟩, by simp [vk1]⟩
  obtain ⟨v, hv_li, hv_mono, hv_min⟩ := hbuild d le_rfl
  refine ⟨v, hv_li, ?_⟩
  let lam : Fin d → ℝ := fun k => nrm (fun i => (v k i : ℝ))
  have hlam_pos : ∀ k : Fin d, 0 < lam k := fun k =>
    hnrm_pos _ (hv_li.ne_zero k)
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (v k i : ℝ)
  have hP_unit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    obtain ⟨c, hc_ne, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc_ne; ext k
    exact Fintype.linearIndependent_iff.mp hv_li c (by
      ext i; have hi := congrFun hPc i
      simpa [Matrix.mulVec, dotProduct, P, mul_comm] using hi) k
  have hP_det_pos : 0 < |P.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hP_unit)
  have hM_det_pos : 0 < |M.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hM)
  let K' : Set (Fin d → ℝ) := {y : Fin d → ℝ | nrm (P.mulVec y) < 1}
  have hK'_open : IsOpen K' := by
    have hcont_coord : ∀ a : Fin d, Continuous (fun y : Fin d → ℝ => |M.mulVec (P.mulVec y) a|) := by
      intro a
      have heq : (fun y : Fin d → ℝ => |M.mulVec (P.mulVec y) a|) =
          fun y => |(Matrix.toLin' (M * P) y) a| := by
        funext y; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      rw [heq]
      exact ((continuous_apply a).comp (Matrix.toLin' (M * P)).continuous_of_finiteDimensional).abs
    have hcont : Continuous (fun y : Fin d → ℝ => nrm (P.mulVec y)) := by
      have haux : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
          Continuous (fun y : Fin d → ℝ => s.sup' hs (fun i => |M.mulVec (P.mulVec y) i|)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert a s ha ih =>
          intro _; by_cases hs : s.Nonempty
          · simp only [Finset.sup'_insert hs]
            exact (hcont_coord a).max (ih hs)
          · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst hsemp; simpa using hcont_coord a
      exact haux Finset.univ Finset.univ_nonempty
    exact isOpen_lt hcont continuous_const
  have hK'_conv : Convex ℝ K' := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    simp only [Set.mem_ofPred_eq, K', nrm, Finset.sup'_lt_iff] at hy1 hy2 ⊢
    intro i _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * M.mulVec (P.mulVec y1) i + b * M.mulVec (P.mulVec y2) i|
        ≤ |a * M.mulVec (P.mulVec y1) i| + |b * M.mulVec (P.mulVec y2) i| := abs_add_le _ _
      _ = a * |M.mulVec (P.mulVec y1) i| + b * |M.mulVec (P.mulVec y2) i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith [hy2 i (Finset.mem_univ i)]
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith [hy1 i (Finset.mem_univ i)]
            · nlinarith [hy1 i (Finset.mem_univ i), hy2 i (Finset.mem_univ i)]
      _ = 1 := by linarith
  have hK'_sym : ∀ y ∈ K', -y ∈ K' := by
    intro y hy; simp only [K', Set.mem_ofPred_eq, nrm, Matrix.mulVec_neg, Pi.neg_apply, abs_neg] at hy ⊢; exact hy
  have hK'_vol : volume K' = ENNReal.ofReal ((2 : ℝ) ^ d / (|M.det| * |P.det|)) := by
    let MP : Matrix (Fin d) (Fin d) ℝ := M * P
    have hMP_det : MP.det = M.det * P.det := Matrix.det_mul M P
    have hMP_ne : MP.det ≠ 0 := by rw [hMP_det]; exact mul_ne_zero (isUnit_iff_ne_zero.mp hM) (isUnit_iff_ne_zero.mp hP_unit)
    have hpre : K' = (Matrix.toLin' MP) ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (-1 : ℝ) 1) := by
      ext y
      simp only [K', Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
        forall_true_left, nrm, Finset.sup'_lt_iff, Finset.mem_univ, MP, Matrix.toLin'_apply,
        ← Matrix.mulVec_mulVec, abs_lt]
    rw [hpre, Measure.addHaar_preimage_linearMap volume (by rw [LinearMap.det_toLin']; exact hMP_ne)]
    rw [LinearMap.det_toLin', hMP_det, abs_inv, abs_mul, Real.volume_pi_Ioo]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hK'_bdd : Bornology.IsBounded K' := by
    let MPinv : Matrix (Fin d) (Fin d) ℝ := (M * P)⁻¹
    have hMP_unit : IsUnit (M * P).det := by rw [Matrix.det_mul]; exact hM.mul hP_unit
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : Fin d, |MPinv i j|) + 1
    have hB_nn : 0 ≤ B := by
      unfold B
      have h0 := Finset.le_sup' (f := fun i => ∑ j : Fin d, |MPinv i j|) (Finset.mem_univ ⟨0, hd⟩)
      have hsum : 0 ≤ ∑ j : Fin d, |MPinv ⟨0, hd⟩ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro i
    have hy_eq : y i = MPinv.mulVec ((M * P).mulVec y) i := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMP_unit, Matrix.one_mulVec]
    rw [Real.norm_eq_abs, hy_eq, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin d, MPinv i j * (M * P).mulVec y j|
        ≤ ∑ j : Fin d, |MPinv i j| * |(M * P).mulVec y j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin d, |MPinv i j| * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := (Finset.sup'_lt_iff _).mp (show nrm (P.mulVec y) < 1 from hy) j (Finset.mem_univ j)
          rw [← Matrix.mulVec_mulVec]; exact h1.le
      _ ≤ B := by simp only [mul_one]; linarith [Finset.le_sup' (fun r => ∑ j : Fin d, |MPinv r j|) (Finset.mem_univ i)]
  have hdav : ∀ (t k : ℕ), (ht : t < d) → (hk : k + t = d) →
      ∃ Sk : Set (Fin d → ℝ),
        MeasurableSet Sk ∧ Bornology.IsBounded Sk ∧
        volume Sk = ENNReal.ofReal (((lam ⟨k - 1, by omega⟩) ^ k *
          (∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j.val), lam j)) / (2 : ℝ) ^ d) * volume K' ∧
        (∀ z : Fin (d - k) → ℝ,
          let Uz : Set (Fin k → ℝ) := {w | (fun i : Fin d =>
            if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) ∈ Sk}
          IsOpen Uz ∧ Convex ℝ Uz) ∧
        (∀ m : ℕ, k ≤ m → (hm : m ≤ d) → ∀ p ∈ Sk, ∀ q ∈ Sk,
          (∀ i : Fin d, m ≤ i.val → p i = q i) →
          p - q ∈ (lam ⟨m - 1, by omega⟩) • K') := by
    intro t
    induction t with
    | zero =>
      intro k _ hk
      change k = d at hk
      subst k
      let r := lam ⟨d - 1, by omega⟩ / 2
      have hr_pos : 0 < r := half_pos (hlam_pos _)
      have hrK'_bdd : Bornology.IsBounded (r • K') := by
        obtain ⟨R, hR⟩ := hK'_bdd.subset_closedBall 0
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨|r| * R, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hR ha) (abs_nonneg r)
      refine ⟨r • K', (hK'_open.smul₀ hr_pos.ne').measurableSet, hrK'_bdd, ?_, ?_, ?_⟩
      · rw [Measure.addHaar_smul_of_nonneg volume hr_pos.le, Module.finrank_fin_fun]
        have hfilt : Finset.univ.filter (fun j : Fin d => d ≤ j.val) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
          exact j.is_lt
        rw [hfilt, Finset.prod_empty, mul_one, div_pow]
      · intro z
        have heq : {w : Fin d → ℝ | (fun i : Fin d => if h : i.val < d then w ⟨i.val, h⟩ else z ⟨i.val - d, by omega⟩) ∈ r • K'} = r • K' := by
          ext w; simp only [Set.mem_ofPred_eq]
          have : (fun i : Fin d => if h : i.val < d then w ⟨i.val, h⟩ else z ⟨i.val - d, by omega⟩) = w := by
            ext i; simp [i.is_lt]
          rw [this]
        rw [heq]
        exact ⟨hK'_open.smul₀ hr_pos.ne', hK'_conv.smul r⟩
      · intro m hm hmd p hp q hq _
        have hmeq : m = d := by omega
        subst hmeq
        rcases hp with ⟨a, ha, rfl⟩
        rcases hq with ⟨b, hb, rfl⟩
        have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b) ∈ K' :=
          hK'_conv ha (hK'_sym b hb) (by norm_num) (by norm_num) (by norm_num)
        refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b), hmid, ?_⟩
        ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, r]
        ring
    | succ t ih =>
      intro k ht hk
      obtain ⟨Sk1, hSk1_meas, hSk1_bdd, hSk1_vol, hSk1_slice, hSk1_diff⟩ := ih (k + 1) (by omega) (by omega)
      have hk_pos : 1 ≤ k := by omega
      let θ : ℝ := lam ⟨k - 1, by omega⟩ / lam ⟨k, by omega⟩
      have hθ_pos : 0 < θ := div_pos (hlam_pos _) (hlam_pos _)
      have hθ_le : θ ≤ 1 := (div_le_one (hlam_pos _)).mpr (hv_mono ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by show k - 1 ≤ k; omega))
      have hSk1_kslice : ∀ z : Fin (d - k) → ℝ,
          let Uz : Set (Fin k → ℝ) := {w | (fun i : Fin d =>
            if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) ∈ Sk1}
          IsOpen Uz ∧ Convex ℝ Uz := by
        intro z
        let z' : Fin (d - (k + 1)) → ℝ := fun j => z ⟨j.val + 1, by omega⟩
        let xk : ℝ := z ⟨0, by omega⟩
        let emb : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun w i =>
          if h : i.val < k then w ⟨i.val, h⟩ else xk
        have hemb_cont : Continuous emb := continuous_pi fun i => by
          by_cases h : i.val < k
          · have heq : (fun w : Fin k → ℝ => emb w i) = fun w => w ⟨i.val, h⟩ := by
              ext w; simp only [emb, h, dite_true]
            rw [heq]; exact continuous_apply _
          · have heq : (fun w : Fin k → ℝ => emb w i) = fun _ => xk := by
              ext w; simp only [emb, h, dite_false]
            rw [heq]; exact continuous_const
        have hpre : {w : Fin k → ℝ | (fun i : Fin d => if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) ∈ Sk1} =
            emb ⁻¹' {w1 : Fin (k + 1) → ℝ | (fun i : Fin d => if h : i.val < k + 1 then w1 ⟨i.val, h⟩ else z' ⟨i.val - (k + 1), by omega⟩) ∈ Sk1} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          suffices heq : (fun i : Fin d => if h : i.val < k then w ⟨i.val, h⟩ else z ⟨i.val - k, by omega⟩) =
              (fun i : Fin d => if h : i.val < k + 1 then emb w ⟨i.val, h⟩ else z' ⟨i.val - (k + 1), by omega⟩) by
            rw [heq]
          ext i; simp only [emb, z', xk]
          by_cases h1 : i.val < k
          · have h2 : i.val < k + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : i.val < k + 1
            · have hi : i.val = k := by omega
              simp [hi]
            · simp only [h1, h2, dite_false]
              congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hpre]
        obtain ⟨hopen1, hconv1⟩ := hSk1_slice z'
        constructor
        · exact hopen1.preimage hemb_cont
        · intro w1 hw1 w2 hw2 a b ha hb hab
          have haff : emb (a • w1 + b • w2) = a • emb w1 + b • emb w2 := by
            ext i; simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · rfl
            · linear_combination xk * hab.symm
          rw [Set.mem_preimage, haff]; exact hconv1 hw1 hw2 ha hb hab
      obtain ⟨Sk, hSk_sub, hSk_meas, hSk_bdd, hSk_vol, hSk_slice, hSk_diff⟩ :=
        davenport_compress_step (by omega : k ≤ d) hθ_pos hθ_le hSk1_meas hSk1_bdd hSk1_kslice
      refine ⟨Sk, hSk_meas, hSk_bdd, ?_, hSk_slice, ?_⟩
      ·
        rw [hSk_vol, hSk1_vol, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hθ_pos.le k)]
        congr 2
        have hfilt : Finset.univ.filter (fun j : Fin d => k ≤ j.val) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin d => k + 1 ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, by omega⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => k + 1 ≤ j.val) := by
          simp
        rw [hfilt, Finset.prod_insert hnotmem]
        have hsimp : lam ⟨k + 1 - 1, by omega⟩ = lam ⟨k, by omega⟩ := rfl
        rw [hsimp]
        have hlam_ne : lam ⟨k, by omega⟩ ≠ 0 := (hlam_pos _).ne'
        unfold θ
        rw [div_pow, pow_succ]
        field_simp [hlam_ne]
      · intro m hm hmd p hp q hq htail
        rcases eq_or_lt_of_le hm with rfl | hgt
        · obtain ⟨a, ha, b, hb, hab_tail, hpq⟩ := hSk_diff p hp q hq htail
          have hab_k1 : ∀ i : Fin d, k + 1 ≤ i.val → a i = b i := fun i hi => (hab_tail i (by omega)).1
          have hmem := hSk1_diff (k + 1) le_rfl (by omega) a ha b hb hab_k1
          rcases hmem with ⟨u, hu, hu_eq⟩
          refine ⟨u, hu, ?_⟩
          rw [hpq, ← hu_eq, smul_smul]
          change (lam ⟨k - 1, by omega⟩) • u = (θ * lam ⟨k + 1 - 1, by omega⟩) • u
          congr 1
          have hne : lam ⟨k, by omega⟩ ≠ 0 := (hlam_pos _).ne'
          unfold θ
          change lam ⟨k - 1, by omega⟩ = lam ⟨k - 1, by omega⟩ / lam ⟨k, by omega⟩ * lam ⟨k, by omega⟩
          exact (div_mul_cancel₀ _ hne).symm
        · exact hSk1_diff m (by omega) hmd p (hSk_sub hp) q (hSk_sub hq) htail
  obtain ⟨S1, hS1_meas, _, hS1_vol, _, hS1_diff⟩ := hdav (d - 1) 1 (by omega) (by omega)
  let T1 : Set (Fin d → ℝ) := (Matrix.toLin' P) '' S1
  have hT1_meas : MeasurableSet T1 := by
    have hpre : T1 = (Matrix.toLin' P⁻¹) ⁻¹' S1 := by
      ext x; simp only [T1, Set.mem_image, Set.mem_preimage, Matrix.toLin'_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
      · intro hx; exact ⟨P⁻¹.mulVec x, hx, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]⟩
    rw [hpre]; exact hS1_meas.preimage (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional.measurable
  have hT1_pack : ∀ x ∈ T1, ∀ y ∈ T1, (∀ i, ∃ z : ℤ, x i - y i = z) → x = y := by
    intro x hx y hy hz
    choose z hz_eq using hz
    by_contra hxy
    have hz_ne : z ≠ 0 := by
      intro h0; apply hxy; ext i; have := hz_eq i; rw [h0] at this; simp at this; linarith
    rcases hx with ⟨p, hp, rfl⟩
    rcases hy with ⟨q, hq, rfl⟩
    have hpq_ne : p ≠ q := fun h => hxy (by rw [h])
    let Sdiff : Finset (Fin d) := Finset.univ.filter (fun i => p i ≠ q i)
    have hSdiff_ne : Sdiff.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let iMax : Fin d := Sdiff.max' hSdiff_ne
    have hiMax_ne : p iMax ≠ q iMax := (Finset.mem_filter.mp (Finset.max'_mem Sdiff hSdiff_ne)).2
    have htail : ∀ i : Fin d, iMax.val + 1 ≤ i.val → p i = q i := by
      intro i hi; by_contra hne
      have hle := Finset.le_max' Sdiff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have : i.val ≤ iMax.val := hle
      omega
    have hmem := hS1_diff (iMax.val + 1) (by omega) (by omega) p hp q hq htail
    rcases hmem with ⟨u, hu, hu_eq⟩
    have hPz : (fun i => (z i : ℝ)) = P.mulVec (p - q) := by
      ext i; rw [← hz_eq i]; simp [Matrix.toLin'_apply, Matrix.mulVec_sub]
    have hnrm_lt : nrm (fun i => (z i : ℝ)) < lam iMax := by
      rw [hPz, ← hu_eq, Matrix.mulVec_smul]
      have hpos := hlam_pos iMax
      have hsc : nrm (lam iMax • P.mulVec u) = lam iMax * nrm (P.mulVec u) := by
        unfold nrm
        have haux : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
            s.sup' hs (fun i => |M.mulVec (lam iMax • P.mulVec u) i|) =
              lam iMax * s.sup' hs (fun i => |M.mulVec (P.mulVec u) i|) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
          | insert a s ha ih =>
            intro _; by_cases hs : s.Nonempty
            · rw [Finset.sup'_insert hs, Finset.sup'_insert hs, ih hs, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
                abs_mul, abs_of_pos hpos, mul_max_of_nonneg _ _ hpos.le]
            · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
              subst hsemp
              simp [Matrix.mulVec_smul, abs_mul, abs_of_pos hpos]
        exact haux Finset.univ Finset.univ_nonempty
      have hiMax_eq : (⟨iMax.val + 1 - 1, by omega⟩ : Fin d) = iMax := Fin.ext (by simp)
      rw [hiMax_eq, hsc]
      have hu_lt : nrm (P.mulVec u) < 1 := hu
      nlinarith
    have hz_not_span : (fun i => (z i : ℝ)) ∉
        Submodule.span ℝ (Set.range fun r : {r : Fin d // r < iMax} => (fun i => (v r.1 i : ℝ))) := by
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      let cFull : Fin d → ℝ := fun r => if hr : r < iMax then c ⟨r, hr⟩ else 0
      have hPc : P.mulVec cFull = fun i => (z i : ℝ) := by
        rw [← hc]; ext i
        simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, cFull]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin d => r < iMax)]
        have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin d => ¬ r < iMax),
            (v r i : ℝ) * (if hr : r < iMax then c ⟨r, hr⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp only [(Finset.mem_filter.mp hr).2, dite_false, mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨r, hr⟩ _; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
        · intro r hr; simp only [(Finset.mem_filter.mp hr).2, dite_true]; exact mul_comm _ _
      have hpeq : cFull = p - q := by
        have h1 := congrArg (Matrix.mulVec P⁻¹) (hPc.trans hPz)
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit,
          Matrix.one_mulVec, Matrix.one_mulVec] at h1
      have hiMax_0 : cFull iMax = 0 := by simp [cFull]
      have hdiff0 : p iMax - q iMax = 0 := by rw [← Pi.sub_apply, ← hpeq, hiMax_0]
      exact hiMax_ne (sub_eq_zero.mp hdiff0)
    have hge := hv_min iMax z hz_not_span
    linarith
  have hT1_le1 : volume T1 ≤ 1 := volume_le_one_of_disjoint_int_translates hT1_meas hT1_pack
  have hT1_vol : volume T1 = ENNReal.ofReal ((∏ k : Fin d, lam k) / |M.det|) := by
    have h1 : volume T1 = ENNReal.ofReal |P.det| * volume S1 := by
      have hpre : T1 = (Matrix.toLin' P⁻¹) ⁻¹' S1 := by
        ext x; simp only [T1, Set.mem_image, Set.mem_preimage, Matrix.toLin'_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩; rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec]
        · intro hx; exact ⟨P⁻¹.mulVec x, hx, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]⟩
      rw [hpre, Measure.addHaar_preimage_linearMap volume (by
        rw [LinearMap.det_toLin', Matrix.det_nonsing_inv]
        exact isUnit_iff_ne_zero.mp hP_unit.ringInverse)]
      have hdet_eq : |(Matrix.toLin' P⁻¹).det⁻¹| = |P.det| := by
        rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]
      rw [hdet_eq]
    have hS1_nn : 0 ≤ ((lam ⟨1 - 1, by omega⟩) ^ 1 *
        (∏ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ j.val), lam j)) / (2 : ℝ) ^ d :=
      div_nonneg (mul_nonneg (pow_nonneg (hlam_pos _).le _) (Finset.prod_nonneg fun _ _ => (hlam_pos _).le)) (by positivity)
    rw [h1, hS1_vol, hK'_vol, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hS1_nn)]
    congr 1
    have hprod_eq : lam ⟨0, hd⟩ ^ 1 * (∏ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ j.val), lam j) =
        ∏ k : Fin d, lam k := by
      rw [pow_one]
      have huniv : Finset.univ = insert (⟨0, hd⟩ : Fin d) (Finset.univ.filter (fun j : Fin d => 1 ≤ j.val)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
        omega
      have hnot : (⟨0, hd⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => 1 ≤ j.val) := by simp
      conv_rhs => rw [huniv, Finset.prod_insert hnot]
    have hlam0 : lam ⟨1 - 1, by omega⟩ = lam ⟨0, hd⟩ := rfl
    rw [hlam0, hprod_eq]
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [hP_det_pos.ne', hM_det_pos.ne', h2ne]
  rw [hT1_vol, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hT1_le1
  exact (div_le_one hM_det_pos).mp hT1_le1


namespace BoundedDensityProb

variable {a b : ℝ} (bd : BoundedDensityProb a b)

private lemma log_norm_eval_eq_sum_roots_mm (Q : ℤ[X]) (hQ : Q ≠ 0) (z : ℂ)
    (hne : ∀ α ∈ (toC Q).roots, z - α ≠ 0) :
    Real.log ‖(toC Q).eval z‖ =
      Real.log ‖(toC Q).leadingCoeff‖ + ((toC Q).roots.map (fun α => Real.log ‖z - α‖)).sum := by
  have hQ' : toC Q ≠ 0 := toC_ne_zero hQ
  have hlc : (toC Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ'
  have hfac : (toC Q).eval z =
      (toC Q).leadingCoeff * ((toC Q).roots.map (fun α => z - α)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits (toC Q)).eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod]
    congr 1; simp [Multiset.map_map]
  rw [hfac, norm_mul, Multiset.norm_prod, Multiset.map_map]
  simp only [Function.comp_def]
  have hprod_ne : (((toC Q).roots.map (fun α => ‖z - α‖)).prod) ≠ 0 := by
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]; rintro ⟨α, hα, h0⟩
    exact hne α hα (norm_eq_zero.mp h0)
  rw [Real.log_mul (norm_ne_zero_iff.mpr hlc) hprod_ne, Real.log_multiset_prod, Multiset.map_map]
  · simp only [Function.comp_def]
  · intro x hx; rw [Multiset.mem_map] at hx; obtain ⟨α, hα, rfl⟩ := hx
    exact norm_ne_zero_iff.mpr (hne α hα)

private lemma integral_log_abs_evalR_eq_sum_roots (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnoatom : ∀ x : ℝ, μ {x} = 0)
    (hlog_int : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ)
    (P : ℤ[X]) (hP : P ≠ 0) :
    μ {y : ℝ | evalR P y = 0} = 0 ∧
    Integrable (fun y : ℝ => Real.log |evalR P y|) μ ∧
    (∫ y, Real.log |evalR P y| ∂μ) =
      Real.log |(P.leadingCoeff : ℝ)| +
        ((toC P).roots.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum := by
  have hP' : toC P ≠ 0 := toC_ne_zero hP
  have hlc_abs : ‖(toC P).leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    rw [leadingCoeff_toC, Complex.norm_intCast]
  have hevalC : ∀ y : ℝ, (toC P).eval (y : ℂ) = ((evalR P y : ℝ) : ℂ) := by
    intro y; unfold evalR toC
    have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
    rw [hhom, ← Polynomial.map_map]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := P.map (Int.castRingHom ℝ)) (x := y)
  let S : Set ℝ := {y : ℝ | evalR P y = 0}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ Complex.re '' ((toC P).roots.toFinset : Set ℂ) := by
      intro y hy; refine ⟨(y : ℂ), ?_, Complex.ofReal_re y⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP', IsRoot.def, hevalC y, hy, Complex.ofReal_zero]
    exact ((toC P).roots.toFinset.finite_toSet.image Complex.re).subset hsub
  have hS_null : μ S = 0 := by
    have hbi : S = ⋃ x ∈ hS_fin.toFinset, ({x} : Set ℝ) := by ext y; simp [hS_fin.mem_toFinset]
    rw [hbi]; exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun x _ => hnoatom x
  have hsum_int : ∀ s : Multiset ℂ,
      Integrable (fun y : ℝ => (s.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) μ ∧
      (∫ y, (s.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum ∂μ) =
        (s.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | cons β t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨(hlog_int β).add ih.1, by rw [integral_add (hlog_int β) ih.1, ih.2]⟩
  obtain ⟨hroots_int, hroots_eq⟩ := hsum_int (toC P).roots
  have hae : (fun y : ℝ => Real.log |evalR P y|) =ᵐ[μ]
      (fun y : ℝ => Real.log |(P.leadingCoeff : ℝ)| +
        ((toC P).roots.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) := by
    filter_upwards [compl_mem_ae_iff.mpr hS_null] with y hy
    have hne : ∀ β ∈ (toC P).roots, (y : ℂ) - β ≠ 0 := by
      intro β hβ h0; apply hy
      have hyβ : (y : ℂ) = β := sub_eq_zero.mp h0
      have h0C : (toC P).eval (y : ℂ) = 0 := by rw [hyβ]; exact (mem_roots hP').mp hβ
      rw [hevalC y] at h0C; exact Complex.ofReal_eq_zero.mp h0C
    have hnorm : |evalR P y| = ‖(toC P).eval (y : ℂ)‖ := by rw [hevalC y, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, log_norm_eval_eq_sum_roots_mm P hP (y : ℂ) hne, hlc_abs]
    congr 1; congr 1; exact Multiset.map_congr rfl fun β _ => by rw [norm_sub_rev]
  have hrhs_int : Integrable (fun y : ℝ => Real.log |(P.leadingCoeff : ℝ)| +
      ((toC P).roots.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) μ :=
    (integrable_const _).add hroots_int
  refine ⟨hS_null, hrhs_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add (integrable_const _) hroots_int, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hroots_eq]

theorem smith_prop35 (n m : ℕ) (R : ℤ[X]) (hR0 : R ≠ 0)
    (hR_int : 0 ≤ ∫ x, Real.log |evalR R x| ∂bd.meas)
    (Q : Fin (m + 1) → ℤ[X]) (hQ_deg : ∀ k, (Q k).natDegree ≤ m)
    (hQ_li : LinearIndependent ℚ (fun k : Fin (m + 1) => (Q k).map (Int.castRingHom ℚ))) :
    (((Nat.factorial (m + 1) : ℕ) : ℝ))⁻¹ *
      Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) ≤
    ∏ k : Fin (m + 1), smithNormZ bd.meas a b n (Q k * R) := by
  have := bd.isProbabilityMeasure
  have hnoatom : ∀ c : ℝ, bd.meas {c} = 0 :=
    (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).1
  have hlog_int_all : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) bd.meas :=
    (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.1
  have hlogR_info := integral_log_abs_evalR_eq_sum_roots bd.meas hnoatom hlog_int_all R hR0
  have hU_int : Integrable (smithPot bd.meas) bd.meas := by
    obtain ⟨MU, hMU⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn bd.smithPot_continuous.continuousOn
    refine Integrable.of_bound bd.smithPot_continuous.aestronglyMeasurable MU ?_
    filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
    exact hMU x hx
  have hseq : ∀ k : ℕ, k ≤ m + 1 →
      ∃ α : Fin k → ℝ,
        (∀ j, α j ∈ Icc a b) ∧ Function.Injective α ∧ (∀ j, evalR R (α j) ≠ 0) ∧
        ((k : ℝ) * (n : ℝ) - (k : ℝ) * (2 * (m : ℝ) + 1 - (k : ℝ)) / 2) * smithEnergy bd.meas ≤
          (∑ j : Fin k, (Real.log |evalR R (α j)| + ((n : ℝ) - ((m + 1 - k : ℕ) : ℝ)) * smithPot bd.meas (α j))) +
            ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), Real.log |α j - α i| := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨α, hα_Icc, hα_inj, hα_R, hα_val⟩ := ih (by omega)
      let g : ℝ → ℝ := fun x =>
        Real.log |evalR R x| + ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithPot bd.meas x +
          ∑ j : Fin k, (Real.log |x - α j| + smithPot bd.meas (α j))
      have hint_j : ∀ j : Fin k, Integrable (fun x : ℝ => Real.log |x - α j| + smithPot bd.meas (α j)) bd.meas := by
        intro j
        have h1 : Integrable (fun x : ℝ => Real.log |x - α j|) bd.meas :=
          (hlog_int_all (α j : ℂ)).congr (ae_of_all _ fun x => by
            dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
        exact h1.add (integrable_const _)
      have hf1 : Integrable (fun x : ℝ => Real.log |evalR R x| + ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithPot bd.meas x) bd.meas :=
        hlogR_info.2.1.add (hU_int.const_mul _)
      have hf2 : Integrable (fun x : ℝ => ∑ j : Fin k, (Real.log |x - α j| + smithPot bd.meas (α j))) bd.meas :=
        integrable_finsetSum _ fun j _ => hint_j j
      have hg_int : Integrable g bd.meas := hf1.add hf2
      have hg_integral : ∫ x, g x ∂bd.meas =
          (∫ x, Real.log |evalR R x| ∂bd.meas) + ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithEnergy bd.meas := by
        unfold g
        rw [integral_add hf1 hf2, integral_add hlogR_info.2.1 (hU_int.const_mul _), integral_const_mul,
          integral_finsetSum _ fun j _ => hint_j j]
        have hsum0 : ∑ j : Fin k, ∫ x, (Real.log |x - α j| + smithPot bd.meas (α j)) ∂bd.meas = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : Integrable (fun x : ℝ => Real.log |x - α j|) bd.meas :=
            (hlog_int_all (α j : ℂ)).congr (ae_of_all _ fun x => by
              dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
          rw [integral_add h1 (integrable_const _), integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_smul]
          unfold smithPot
          have heq : ∫ x, Real.log |x - α j| ∂bd.meas = ∫ x, Real.log |α j - x| ∂bd.meas := by
            congr 1; ext x; rw [abs_sub_comm]
          rw [heq]; ring
        rw [hsum0, add_zero]; rfl
      let bad : Set ℝ := (Icc a b)ᶜ ∪ {x | evalR R x = 0} ∪ ((Finset.univ.image α : Finset ℝ) : Set ℝ)
      have hbad_null : bd.meas bad = 0 := by
        have h3 : bd.meas ((Finset.univ.image α : Finset ℝ) : Set ℝ) = 0 := by
          have hbi : ((Finset.univ.image α : Finset ℝ) : Set ℝ) = ⋃ c ∈ Finset.univ.image α, ({c} : Set ℝ) := by ext y; simp
          rw [hbi]; exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c _ => hnoatom c
        exact measure_union_null (measure_union_null bd.supp_compl hlogR_info.1) h3
      have hex_x : ∃ x ∉ bad, ∫ y, g y ∂bd.meas ≤ g x := by
        by_contra hlt
        push Not at hlt
        have hae_lt : ∀ᵐ x ∂bd.meas, g x < ∫ y, g y ∂bd.meas := by
          filter_upwards [compl_mem_ae_iff.mpr hbad_null] with x hx
          exact hlt x hx
        have hpos : 0 < ∫ x, ((∫ y, g y ∂bd.meas) - g x) ∂bd.meas := by
          have hnn : ∀ᵐ x ∂bd.meas, 0 ≤ (∫ y, g y ∂bd.meas) - g x := hae_lt.mono fun x hx => by linarith
          have hne0 : ∫ x, ((∫ y, g y ∂bd.meas) - g x) ∂bd.meas ≠ 0 := by
            intro h0
            have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hg_int)).mp h0
            have hfalse : ∀ᵐ x ∂bd.meas, False := by
              filter_upwards [hae_lt, hae0] with x h1 h2
              dsimp only [Pi.zero_apply] at h2; linarith
            have huniv0 : bd.meas Set.univ = 0 := by
              rw [ae_iff] at hfalse; simpa only [not_false_eq_true, Set.ofPred_true] using hfalse
            exact absurd huniv0 (by simp)
          exact lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne0.symm
        have hzero : ∫ x, ((∫ y, g y ∂bd.meas) - g x) ∂bd.meas = 0 := by
          rw [integral_sub (integrable_const _) hg_int, integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_smul, sub_self]
        linarith
      obtain ⟨x, hx_good, hgx⟩ := hex_x
      have hx_Icc : x ∈ Icc a b := by by_contra h; exact hx_good (Or.inl (Or.inl h))
      have hx_R : evalR R x ≠ 0 := fun h => hx_good (Or.inl (Or.inr h))
      have hx_ne : ∀ j : Fin k, x ≠ α j := fun j hj =>
        hx_good (Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)))
      let α' : Fin (k + 1) → ℝ := Fin.snoc α x
      refine ⟨α', fun j => Fin.lastCases (by simpa [α'] using hx_Icc) (fun i => by simpa [α'] using hα_Icc i) j,
        ?_, fun j => Fin.lastCases (by simpa [α'] using hx_R) (fun i => by simpa [α'] using hα_R i) j, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
          exfalso; simp only [α', Fin.snoc_last, Fin.snoc_castSucc] at h; exact hx_ne j' h
        · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
          · exfalso; simp only [α', Fin.snoc_last, Fin.snoc_castSucc] at h; exact hx_ne i' h.symm
          · simp only [α', Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hα_inj h)
      ·
        have hstep1 : ∑ j : Fin (k + 1), (Real.log |evalR R (α' j)| + ((n : ℝ) - ((m + 1 - (k + 1) : ℕ) : ℝ)) * smithPot bd.meas (α' j)) =
            (∑ j : Fin k, (Real.log |evalR R (α j)| + ((n : ℝ) - ((m + 1 - k : ℕ) : ℝ)) * smithPot bd.meas (α j))) +
            Real.log |evalR R x| + ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithPot bd.meas x +
            ∑ j : Fin k, smithPot bd.meas (α j) := by
          rw [Fin.sum_univ_castSucc]
          simp only [α', Fin.snoc_castSucc, Fin.snoc_last, Nat.add_sub_add_right]
          have hsub_cast : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by norm_cast; omega
          have hsum_eq : ∑ j : Fin k, (Real.log |evalR R (α j)| + ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithPot bd.meas (α j)) =
              (∑ j : Fin k, (Real.log |evalR R (α j)| + ((n : ℝ) - ((m + 1 - k : ℕ) : ℝ)) * smithPot bd.meas (α j))) +
              ∑ j : Fin k, smithPot bd.meas (α j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [hsub_cast]; ring
          rw [hsum_eq]; ring
        have hstep2 : ∑ j : Fin (k + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), Real.log |α' j - α' i| =
            (∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), Real.log |α j - α i|) +
            ∑ j : Fin k, Real.log |x - α j| := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_bij (fun i hi => ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 j.is_lt⟩) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro i hi
              have hilt : i < j := (Finset.mem_filter.mp hi).2
              exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hilt⟩, Fin.ext rfl⟩
            · intro i hi
              have hilt : i.val < j.val := (Finset.mem_filter.mp hi).2
              have h1 : α' i = α' (⟨i.val, lt_trans hilt j.is_lt⟩ : Fin k).castSucc := congrArg α' (Fin.ext rfl)
              have hi_eq : α' i = α ⟨i.val, lt_trans hilt j.is_lt⟩ := by
                rw [h1]; simp only [α', Fin.snoc_castSucc]
              rw [hi_eq]; simp only [α', Fin.snoc_castSucc]
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j _; exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩, Fin.ext rfl⟩
            · intro i hi
              have hi_lt : i < Fin.last k := (Finset.mem_filter.mp hi).2
              have h1 : α' i = α' (⟨i.val, hi_lt⟩ : Fin k).castSucc := congrArg α' (Fin.ext rfl)
              have hi_eq : α' i = α ⟨i.val, hi_lt⟩ := by
                rw [h1]; simp only [α', Fin.snoc_castSucc]
              rw [hi_eq]; simp only [α', Fin.snoc_last]
        rw [hstep1, hstep2]
        have hgx' : ((n : ℝ) - ((m - k : ℕ) : ℝ)) * smithEnergy bd.meas ≤ g x := by
          linarith [hg_integral, hR_int]
        have hcoeff : ((k + 1 : ℕ) : ℝ) * (n : ℝ) - ((k + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) / 2 =
            ((k : ℝ) * (n : ℝ) - (k : ℝ) * (2 * (m : ℝ) + 1 - (k : ℝ)) / 2) + ((n : ℝ) - ((m - k : ℕ) : ℝ)) := by
          have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hmk]; push_cast; ring
        rw [hcoeff, add_mul]
        unfold g at hgx'
        rw [Finset.sum_add_distrib] at hgx'
        linarith
  obtain ⟨α, hα_Icc, hα_inj, hα_R, hα_val⟩ := hseq (m + 1) le_rfl
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun k j => (Q k).coeff j.val
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    let AQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := A.map (Int.castRingHom ℚ)
    have hAQ0 : AQ.det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix A).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨c, hc_ne, hcAQ⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hAQ0
    apply hc_ne; ext k
    exact Fintype.linearIndependent_iff.mp hQ_li c (by
      ext j
      simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map,
        Int.coe_castRingHom, Polynomial.coeff_zero]
      by_cases hjm : j < m + 1
      · have hj := congrFun hcAQ ⟨j, hjm⟩
        simpa [Matrix.vecMul, dotProduct, AQ, A] using hj
      · exact Finset.sum_eq_zero fun r _ => by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQ_deg r; omega), Int.cast_zero, mul_zero]) k
  have hA_abs_ge1 : (1 : ℝ) ≤ |(A.map (Int.castRingHom ℝ)).det| := by
    change (1 : ℝ) ≤ |((Int.castRingHom ℝ).mapMatrix A).det|
    rw [← RingHom.map_det]
    change (1 : ℝ) ≤ |(A.det : ℝ)|
    exact_mod_cast Int.one_le_abs hA_det_ne
  let v : Fin (m + 1) → ℝ := fun i => |evalR R (α i)| * (smithWeight bd.meas (α i)) ^ n
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.vandermonde α
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal v
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := D * V * (A.map (Int.castRingHom ℝ))ᵀ
  have hB_entry : ∀ i k : Fin (m + 1), B i k = v i * evalR (Q k) (α i) := by
    intro i k
    have hB_eq : B = D * (V * (A.map (Int.castRingHom ℝ))ᵀ) := Matrix.mul_assoc D V _
    rw [hB_eq, show D = Matrix.diagonal v from rfl, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.mul_apply, V, Matrix.vandermonde_apply,
      Matrix.transpose_apply, Matrix.map_apply, A, Int.coe_castRingHom]
    congr 1
    unfold evalR
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int]; have := hQ_deg k; omega),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.coeff_map, mul_comm]
  have hB_det_ge : (∏ i : Fin (m + 1), v i) * (∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i|) ≤ |B.det| := by
    have hdet : B.det = (∏ i : Fin (m + 1), v i) * V.det * (A.map (Int.castRingHom ℝ)).det := by
      simp [B, Matrix.det_mul, D, Matrix.det_diagonal, Matrix.det_transpose]
    have hVdet : |V.det| = ∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i| := by
      rw [Matrix.det_vandermonde, Finset.abs_prod]
      have hswap : ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |α j - α i| =
          ∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i| := by
        simp only [Finset.prod_filter]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
        congr 1; ext j; simp
      rw [← hswap]
      refine Finset.prod_congr rfl fun i _ => by rw [Finset.abs_prod]
    rw [hdet, abs_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (bd.smithWeight_pos _).le n)), hVdet]
    have hnn : 0 ≤ (∏ i : Fin (m + 1), v i) * (∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i|) := by
      refine mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (bd.smithWeight_pos _).le n))
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
    nlinarith
  have hB_det_le : |B.det| ≤ ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ k : Fin (m + 1), smithNormZ bd.meas a b n (Q k * R) := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ σ : Equiv.Perm (Fin (m + 1)),
        |Equiv.Perm.sign σ • ∏ k : Fin (m + 1), B (σ k) k| ≤ ∏ k : Fin (m + 1), smithNormZ bd.meas a b n (Q k * R) := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg (B (σ k) k)) fun k _ => ?_
      rw [hB_entry (σ k) k]
      unfold v smithNormZ
      have hval : |(|evalR R (α (σ k))| * (smithWeight bd.meas (α (σ k))) ^ n) * evalR (Q k) (α (σ k))| =
          (smithWeight bd.meas (α (σ k))) ^ n * ‖(toC (Q k * R)).eval (α (σ k) : ℂ)‖ := by
        have hev : (toC (Q k * R)).eval (α (σ k) : ℂ) = ((evalR (Q k) (α (σ k)) * evalR R (α (σ k)) : ℝ) : ℂ) := by
          unfold AuxCommon.toC evalR
          have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
          rw [Polynomial.map_mul, Polynomial.eval_mul, hcomp, ← Polynomial.map_map, ← Polynomial.map_map,
            show (α (σ k) : ℂ) = Complex.ofRealHom (α (σ k)) from rfl,
            Polynomial.eval_map_apply, Polynomial.eval_map_apply]
          simp
        rw [hev, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_abs,
          abs_of_nonneg (pow_nonneg (bd.smithWeight_pos _).le n)]
        ring
      rw [hval]
      exact bd.le_smithNormC n (toC (Q k * R)) (hα_Icc (σ k))
    calc ∑ σ : Equiv.Perm (Fin (m + 1)), |Equiv.Perm.sign σ • ∏ k : Fin (m + 1), B (σ k) k|
        ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), ∏ k : Fin (m + 1), smithNormZ bd.meas a b n (Q k * R) :=
          Finset.sum_le_sum fun σ _ => heach σ
      _ = ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ k : Fin (m + 1), smithNormZ bd.meas a b n (Q k * R) := by
          simp [Fintype.card_perm, Fintype.card_fin]
  have hexp_le : Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) ≤
      (∏ i : Fin (m + 1), v i) * (∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i|) := by
    have hprod_pos : 0 < (∏ i : Fin (m + 1), v i) * (∏ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i|) := by
      refine mul_pos (Finset.prod_pos fun i _ => mul_pos (abs_pos.mpr (hα_R i)) (pow_pos (bd.smithWeight_pos _) n))
        (Finset.prod_pos fun j _ => Finset.prod_pos fun i hi =>
          abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm))))
    rw [← Real.log_le_log_iff (Real.exp_pos _) hprod_pos, Real.log_exp,
      Real.log_mul (Finset.prod_pos fun i _ => mul_pos (abs_pos.mpr (hα_R i)) (pow_pos (bd.smithWeight_pos _) n)).ne'
        (Finset.prod_pos fun j _ => Finset.prod_pos fun i hi =>
          abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm)))).ne',
      Real.log_prod fun i _ => (mul_pos (abs_pos.mpr (hα_R i)) (pow_pos (bd.smithWeight_pos _) n)).ne',
      Real.log_prod fun j _ => (Finset.prod_pos fun i hi =>
        abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm)))).ne']
    have hlog_v : ∀ i : Fin (m + 1), Real.log (v i) = Real.log |evalR R (α i)| + (n : ℝ) * smithPot bd.meas (α i) := by
      intro i; unfold v smithWeight
      rw [Real.log_mul (abs_pos.mpr (hα_R i)).ne' (pow_pos (Real.exp_pos _) n).ne',
        ← Real.exp_nat_mul, Real.log_exp]
    have hlog_d : ∀ j : Fin (m + 1),
        Real.log (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), |α j - α i|) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), Real.log |α j - α i| := fun j =>
      Real.log_prod fun i hi => (abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm)))).ne'
    rw [Finset.sum_congr rfl (fun i _ => hlog_v i), Finset.sum_congr rfl (fun j _ => hlog_d j)]
    have hcoeff : ((m + 1 : ℕ) : ℝ) * (n : ℝ) - ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1 - ((m + 1 : ℕ) : ℝ)) / 2 =
        (m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2 := by push_cast; ring
    simpa only [Nat.sub_self, Nat.cast_zero, sub_zero, hcoeff] using hα_val
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [inv_mul_le_iff₀ hfac_pos]
  exact hexp_le.trans (hB_det_ge.trans hB_det_le)

noncomputable def polyOfVecZ {n : ℕ} (c : Fin (n + 1) → ℤ) : ℤ[X] :=
  ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.val

lemma natDegree_polyOfVecZ_le {n : ℕ} (c : Fin (n + 1) → ℤ) : (polyOfVecZ c).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun j _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.is_lt)⟩

lemma coeff_polyOfVecZ {n : ℕ} (c : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    (polyOfVecZ c).coeff j.val = c j := by
  unfold polyOfVecZ
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp only [hne, ite_false]
  · intro h; exact (h (Finset.mem_univ j)).elim

theorem smith_prop36 :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∃ Q : Fin (n + 1) → ℤ[X],
        (∀ i, (Q i).natDegree ≤ n) ∧
        LinearIndependent ℚ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℚ)) ∧
        (∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i)) ≤
          (n : ℝ) ^ (C * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
  have hM_pos : 0 < bd.M := bd.hM_pos
  obtain ⟨Capp, happ⟩ := bd.approx_poly_bounds
  obtain ⟨Cmk, hCmk_ge1, hmark⟩ := bd.markov_div_root
  obtain ⟨MU, hMU⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn bd.smithPot_continuous.continuousOn
  let L : ℝ := max (b - a) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hba_le_L : b - a ≤ L := le_max_left _ _
  let Kconst : ℝ := (2 * Cmk * 16 * Real.exp (|MU| + |smithEnergy bd.meas| + 1) * L) + 10
  obtain ⟨Kexp, hKexp⟩ := exists_nat_gt (2 * Kconst + 10 * Capp + 30)
  refine ⟨Kexp, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn1_ge2 : 2 ≤ n + 1 := by omega
  obtain ⟨α, hα_pos, hα_step, _, _, hα_pt, hα_disc⟩ := happ (n + 1) hn1_ge2
  have hα_Icc : ∀ k : Fin (n + 1), α k ∈ Icc a b := fun k => ⟨(hα_pos k).1.le, (hα_pos k).2⟩
  have hα_inj : Function.Injective α := by
    intro i j hij
    by_contra hne
    have haux : ∀ u v : Fin (n + 1), u < v → α u < α v := by
      intro u v huv
      have hd : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < n + 1) → 0 < d → α ⟨k, by omega⟩ < α ⟨k + d, hk⟩ := by
        intro d; induction d with
        | zero => intro _ _ h; omega
        | succ d ih =>
          intro k hk _
          have hst : 1 / (bd.M * ((n + 1 : ℕ) : ℝ)) ≤ α ⟨k + (d + 1), hk⟩ - α ⟨k + d, by omega⟩ :=
            hα_step ⟨k + d, by omega⟩ hk
          have hpos : (0 : ℝ) < 1 / (bd.M * ((n + 1 : ℕ) : ℝ)) := by positivity
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp only [Nat.add_zero] at hst ⊢; linarith
          · exact (ih k (by omega) hd).trans (by linarith)
      have h := hd (v.val - u.val) u.val (by omega) (by omega)
      have h1 : (⟨u.val, by omega⟩ : Fin (n + 1)) = u := Fin.ext rfl
      have h2 : (⟨u.val + (v.val - u.val), by omega⟩ : Fin (n + 1)) = v := Fin.ext (by simp; omega)
      rwa [h1, h2] at h
    rcases lt_or_gt_of_ne hne with h | h
    · exact (haux i j h).ne hij
    · exact (haux j i h).ne hij.symm
  let Pn1 : ℂ[X] := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (α j : ℂ))
  let Pk : Fin (n + 1) → ℂ[X] := fun k => ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (α j : ℂ))
  have hPn1_eval : ∀ z : ℂ, Pn1.eval z = ∏ j : Fin (n + 1), (z - (α j : ℂ)) := fun z => by
    unfold Pn1; rw [Polynomial.eval_prod]; refine Finset.prod_congr rfl fun _ _ => by simp
  have hPk_eval : ∀ k : Fin (n + 1), ∀ z : ℂ, (Pk k).eval z = ∏ j ∈ Finset.univ.erase k, (z - (α j : ℂ)) := fun k z => by
    unfold Pk; rw [Polynomial.eval_prod]; refine Finset.prod_congr rfl fun _ _ => by simp
  have hPk_div : ∀ k : Fin (n + 1), Pk k = Pn1 /ₘ (Polynomial.X - Polynomial.C (α k : ℂ)) := by
    intro k
    have hmon := Polynomial.monic_X_sub_C (α k : ℂ)
    have hmul : Pn1 = (Polynomial.X - Polynomial.C (α k : ℂ)) * Pk k := by
      unfold Pn1 Pk; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [hmul, Polynomial.mul_divByMonic_cancel_left _ hmon]
  have hPn1_norm : smithNormC bd.meas a b (n + 1) Pn1 ≤ ((n + 1 : ℕ) : ℝ) ^ Capp * L := by
    refine bd.smithNormC_le (n + 1) Pn1 fun x hx => ?_
    rw [hPn1_eval, norm_prod]
    have hnorm : (∏ j : Fin (n + 1), ‖(x : ℂ) - (α j : ℂ)‖) = ∏ j : Fin (n + 1), |x - α j| :=
      Finset.prod_congr rfl fun j _ => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h2 := (hα_pt x hx).2
    have hρ_le_L : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) => |x - α j|) ≤ L := by
      refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans ?_
      have h0Icc := hα_Icc ⟨0, by omega⟩
      rw [abs_le]; exact ⟨by linarith [hx.1, h0Icc.2, hba_le_L], by linarith [hx.2, h0Icc.1, hba_le_L]⟩
    exact h2.trans (mul_le_mul_of_nonneg_left hρ_le_L (by positivity))
  have hPk_norm : ∀ k : Fin (n + 1),
      smithNormC bd.meas a b n (Pk k) ≤
        Real.exp |MU| * (Cmk * (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ Capp * L)) := by
    intro k
    have hdeg_Pn1 : Pn1.natDegree ≤ n + 1 := by
      unfold Pn1
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have hroot_k : Pn1.eval (α k : ℂ) = 0 := by
      rw [hPn1_eval]; exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hmk := hmark (n + 1) (n + 1) Pn1 (α k : ℂ) (by omega) hdeg_Pn1 hroot_k
    rw [← hPk_div k, max_self] at hmk
    have hstep1 : smithNormC bd.meas a b (n + 1) (Pk k) ≤
        Cmk * (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ Capp * L) :=
      hmk.trans (mul_le_mul_of_nonneg_left hPn1_norm (by positivity))
    refine bd.smithNormC_le n (Pk k) fun x hx => ?_
    have hwt_pos : 0 < smithWeight bd.meas x := bd.smithWeight_pos x
    have hUbd : |smithPot bd.meas x| ≤ MU := by simpa [Real.norm_eq_abs] using hMU x hx
    have hwinv : (smithWeight bd.meas x)⁻¹ ≤ Real.exp |MU| := by
      unfold smithWeight; rw [← Real.exp_neg]; apply Real.exp_le_exp.mpr
      have := (abs_le.mp hUbd).1; linarith [le_abs_self MU]
    have hEq : (smithWeight bd.meas x) ^ n * ‖(Pk k).eval (x : ℂ)‖ =
        (smithWeight bd.meas x)⁻¹ * ((smithWeight bd.meas x) ^ (n + 1) * ‖(Pk k).eval (x : ℂ)‖) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hwt_pos.ne']
    rw [hEq]
    exact (mul_le_mul hwinv (bd.le_smithNormC (n + 1) (Pk k) hx) (by positivity) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos _).le)
  let pkVal : Fin (n + 1) → ℝ := fun k => ∏ j ∈ Finset.univ.erase k, |α k - α j|
  have hpkVal_pos : ∀ k : Fin (n + 1), 0 < pkVal k := fun k =>
    Finset.prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k j => (pkVal k)⁻¹ * (α k) ^ j.val
  have hM_det : |M.det| = (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|)⁻¹ := by
    have hM_eq : M = Matrix.diagonal (fun k => (pkVal k)⁻¹) * Matrix.vandermonde α := by
      ext k j; simp [M, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    have hV_abs : |(Matrix.vandermonde α).det| =
        ∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i| := by
      rw [Matrix.det_vandermonde, Finset.abs_prod]
      have hswap : ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |α j - α i| =
          ∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i| := by
        simp only [Finset.prod_filter]; rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_filter]; congr 1; ext j; simp
      rw [← hswap]; refine Finset.prod_congr rfl fun i _ => by rw [Finset.abs_prod]
    have hpk_prod : (∏ k : Fin (n + 1), pkVal k) =
        (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|) ^ 2 := by
      have hsplit : ∀ k : Fin (n + 1), pkVal k =
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), |α k - α i|) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k < i), |α i - α k|) := by
        intro k
        unfold pkVal
        have hunion : Finset.univ.erase k =
            Finset.univ.filter (fun i : Fin (n + 1) => i < k) ∪
            Finset.univ.filter (fun i : Fin (n + 1) => k < i) := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]
          exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (n + 1) => i < k))
            (Finset.univ.filter (fun i : Fin (n + 1) => k < i)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hunion, Finset.prod_union hdisj]
        congr 1; refine Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
      simp_rw [hsplit, Finset.prod_mul_distrib, sq]
      congr 1
      simp only [Finset.prod_filter]
      rw [Finset.prod_comm]
    rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod]
    have hprod_inv : (∏ k : Fin (n + 1), |(pkVal k)⁻¹|) = (∏ k : Fin (n + 1), pkVal k)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => abs_of_pos (inv_pos.mpr (hpkVal_pos k))
    rw [hprod_inv, hpk_prod, hV_abs]
    have hpos : 0 < ∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i| :=
      Finset.prod_pos fun j _ => Finset.prod_pos fun i hi =>
        abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm))
    field_simp [hpos.ne']
  have hM_unit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, abs_zero] at hM_det
    have hpos : 0 < (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|)⁻¹ :=
      inv_pos.mpr (Finset.prod_pos fun j _ => Finset.prod_pos fun i hi =>
        abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm)))
    linarith
  obtain ⟨v, hv_li, hv_prod⟩ := minkowski_second_theorem (Nat.succ_pos n) M hM_unit
  let Q : Fin (n + 1) → ℤ[X] := fun i => polyOfVecZ (v i)
  refine ⟨Q, fun i => natDegree_polyOfVecZ_le (v i), ?_, ?_⟩
  ·
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hR : ∑ k : Fin (n + 1), (c k : ℝ) • (fun j => (v k j : ℝ)) = 0 := by
      ext j
      have hj := congrArg (fun p : ℚ[X] => p.coeff j.val) hc
      simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map,
        Int.coe_castRingHom, Q, coeff_polyOfVecZ, Polynomial.coeff_zero] at hj
      have hjR := congrArg (fun q : ℚ => (q : ℝ)) hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hjR
    intro k
    exact Rat.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp hv_li (fun k => (c k : ℝ)) hR k)
  ·
    let Bpk : ℝ := Real.exp |MU| * (Cmk * (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ Capp * L))
    have hBpk_pos : 0 < Bpk := by positivity
    have hQi_le : ∀ i : Fin (n + 1),
        smithNormZ bd.meas a b n (Q i) ≤
          ((n + 1 : ℕ) : ℝ) * Bpk *
            Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) k|) := by
      intro i
      have hlag : toC (Q i) = ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k := by
        have hdeg_diff : (toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k).natDegree < n + 1 ∨
            toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k = 0 := by
          by_cases h0 : toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k = 0
          · exact Or.inr h0
          · left
            refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
            · rw [AuxCommon.natDegree_toC]; exact (natDegree_polyOfVecZ_le (v i)).trans_lt (Nat.lt_succ_self n)
            · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
              rw [Finset.fold_max_lt]
              refine ⟨Nat.succ_pos n, fun k _ => (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
              unfold Pk
              exact (Polynomial.natDegree_prod_le _ _).trans_lt (by simp)
        have hvanish : ∀ r : Fin (n + 1),
            (toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k).eval (α r : ℂ) = 0 := by
          intro r
          rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
          have hsum_r : ∑ k : Fin (n + 1), (Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k).eval (α r : ℂ) =
              (toC (Q i)).eval (α r : ℂ) := by
            rw [Finset.sum_eq_single r]
            · rw [Polynomial.eval_mul, Polynomial.eval_C]
              have hne : (Pk r).eval (α r : ℂ) ≠ 0 := by
                rw [hPk_eval]; exact Finset.prod_ne_zero_iff.mpr fun j hj =>
                  sub_ne_zero.mpr (Complex.ofReal_injective.ne fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm))
              exact div_mul_cancel₀ _ hne
            · intro k _ hkr
              rw [Polynomial.eval_mul, Polynomial.eval_C, hPk_eval k (α r : ℂ)]
              rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ r⟩) (sub_self _), mul_zero]
            · intro h; exact (h (Finset.mem_univ r)).elim
          rw [hsum_r, sub_self]
        rcases hdeg_diff with hlt | h0
        · by_contra hne
          have hsub : Finset.univ.image (fun r : Fin (n + 1) => (α r : ℂ)) ⊆
              (toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k).roots.toFinset := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), IsRoot.def]; exact hvanish r
          have hc1 : (Finset.univ.image (fun r : Fin (n + 1) => (α r : ℂ))).card = n + 1 := by
            change (Finset.univ.image (Complex.ofReal ∘ α)).card = n + 1
            rw [Finset.card_image_of_injective _ (Complex.ofReal_injective.comp hα_inj), Finset.card_univ, Fintype.card_fin]
          have hc2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (toC (Q i) - ∑ k : Fin (n + 1), Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k))
          have := Finset.card_le_card hsub
          omega
        · exact sub_eq_zero.mp h0
      unfold smithNormZ
      rw [hlag]
      refine (bd.smithNormC_sum_le Finset.univ n _).trans ?_
      have heach : ∀ k : Fin (n + 1),
          smithNormC bd.meas a b n (Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k) ≤
            Bpk * Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) r|) := by
        intro k
        rw [bd.smithNormC_C_mul, norm_div]
        have hnorm_Pk : ‖(Pk k).eval (α k : ℂ)‖ = pkVal k := by
          rw [hPk_eval, norm_prod]; unfold pkVal
          refine Finset.prod_congr rfl fun j _ => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hnorm_Qi : ‖(toC (Q i)).eval (α k : ℂ)‖ = |∑ j : Fin (n + 1), (v i j : ℝ) * (α k) ^ j.val| := by
          have hev : (toC (Q i)).eval (α k : ℂ) = ((∑ j : Fin (n + 1), (v i j : ℝ) * (α k) ^ j.val : ℝ) : ℂ) := by
            unfold Q polyOfVecZ AuxCommon.toC
            simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
              Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
            push_cast; rfl
          rw [hev, Complex.norm_real, Real.norm_eq_abs]
        have hratio : ‖(toC (Q i)).eval (α k : ℂ)‖ / ‖(Pk k).eval (α k : ℂ)‖ =
            |M.mulVec (fun j => (v i j : ℝ)) k| := by
          rw [hnorm_Pk, hnorm_Qi]
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
          have hpull : ∑ j : Fin (n + 1), (pkVal k)⁻¹ * (α k) ^ j.val * (v i j : ℝ) =
              (pkVal k)⁻¹ * ∑ j : Fin (n + 1), (v i j : ℝ) * (α k) ^ j.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hpull, abs_mul, abs_of_pos (inv_pos.mpr (hpkVal_pos k)), div_eq_inv_mul]
        rw [hratio, mul_comm]
        exact mul_le_mul (hPk_norm k)
          (Finset.le_sup' (fun r => |M.mulVec (fun j => (v i j : ℝ)) r|) (Finset.mem_univ k))
          (abs_nonneg _) hBpk_pos.le
      calc ∑ k : Fin (n + 1), smithNormC bd.meas a b n (Polynomial.C ((toC (Q i)).eval (α k : ℂ) / (Pk k).eval (α k : ℂ)) * Pk k)
          ≤ ∑ _k : Fin (n + 1), (Bpk * Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) r|)) :=
            Finset.sum_le_sum fun k _ => heach k
        _ = ((n + 1 : ℕ) : ℝ) * Bpk * Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) r|) := by
            simp [mul_assoc]
    have hprod_le : (∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i)) ≤
        (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) * |M.det| := by
      calc ∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i)
          ≤ ∏ i : Fin (n + 1), (((n + 1 : ℕ) : ℝ) * Bpk *
              Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) k|)) :=
            Finset.prod_le_prod₀ (fun i _ => show 0 ≤ smithNormZ bd.meas a b n (Q i) from bd.smithNormC_nonneg n (toC (Q i)))
              fun i _ => hQi_le i
        _ = (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) *
              ∏ i : Fin (n + 1), Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |M.mulVec (fun j => (v i j : ℝ)) k|) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) * |M.det| :=
            mul_le_mul_of_nonneg_left hv_prod (by positivity)
    have hMdet_le : |M.det| ≤
        (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) * Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
      rw [hM_det]
      have hsq_eq : (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|) ^ 2 =
          ∏ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, |α k - α j| := by
        have hsplit : ∀ k : Fin (n + 1), (∏ j ∈ Finset.univ.erase k, |α k - α j|) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), |α k - α i|) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k < i), |α i - α k|) := by
          intro k
          have hunion : Finset.univ.erase k =
              Finset.univ.filter (fun i : Fin (n + 1) => i < k) ∪
              Finset.univ.filter (fun i : Fin (n + 1) => k < i) := by
            ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (n + 1) => i < k))
              (Finset.univ.filter (fun i : Fin (n + 1) => k < i)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [hunion, Finset.prod_union hdisj]; congr 1; refine Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
        simp_rw [hsplit, Finset.prod_mul_distrib, sq]
        congr 1; simp only [Finset.prod_filter]; rw [Finset.prod_comm]
      have hV_pos : 0 < ∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i| :=
        Finset.prod_pos fun j _ => Finset.prod_pos fun i hi =>
          abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hi).2.ne (hα_inj h.symm))
      rw [inv_le_iff_one_le_mul₀' hV_pos]
      have hsq_ge : (1 : ℝ) ≤ ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) *
          Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) *
          (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|)) ^ 2 := by
        rw [mul_pow, mul_pow, hsq_eq, ← Real.exp_nat_mul]
        have hpow_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)) :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ n + 1 by omega))
        have h1 : (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) ^ 2 *
            Real.exp (2 * ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas)) *
            (∏ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, |α k - α j|) ≥
            ((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)) *
            (Real.exp (((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas) *
              ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))⁻¹ * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * smithEnergy bd.meas))) := by
          have hexp2 : 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) = ((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas := by ring
          rw [hexp2]
          have hstep := mul_le_mul_of_nonneg_left hα_disc (show 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) ^ 2 *
            Real.exp (((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas) by positivity)
          have hsq_le : ((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)) ≤ (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) ^ 2 := by
            nlinarith
          have hstep2 : ((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)) *
              (Real.exp (((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas) *
                ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))⁻¹ * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * smithEnergy bd.meas))) ≤
              (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) ^ 2 *
              (Real.exp (((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas) *
                ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))⁻¹ * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * smithEnergy bd.meas))) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
          linarith
        have hcancel : ((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)) *
            (Real.exp (((n + 1 : ℕ) : ℝ) ^ 2 * smithEnergy bd.meas) *
              ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))⁻¹ * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * smithEnergy bd.meas))) = 1 := by
          rw [mul_left_comm (Real.exp _), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
            ← Real.exp_add]; ring_nf; simp
        linarith
      nlinarith [show 0 ≤ (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) *
        Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) *
        (∏ j : Fin (n + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < j), |α j - α i|) by positivity]
    refine hprod_le.trans ((mul_le_mul_of_nonneg_left hMdet_le (by positivity)).trans ?_)
    have hexp_diff : Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) ≤
        (Real.exp |smithEnergy bd.meas|) ^ (n + 1) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiff : (((n + 1 : ℕ) : ℝ) ^ 2 / 2 - (n : ℝ) ^ 2 / 2) = (n : ℝ) + 1 / 2 := by push_cast; ring
      have hle_abs : ((n : ℝ) + 1 / 2) * smithEnergy bd.meas ≤ ((n + 1 : ℕ) : ℝ) * |smithEnergy bd.meas| := by
        have h1 : (n : ℝ) + 1 / 2 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : smithEnergy bd.meas ≤ |smithEnergy bd.meas| := le_abs_self _
        have h3 : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
        nlinarith [abs_nonneg (smithEnergy bd.meas)]
      have hsub_eq : (((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas - ((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas =
          ((n : ℝ) + 1 / 2) * smithEnergy bd.meas := by rw [← sub_mul, hdiff]
      linarith
    have hstep_exp : (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) *
        ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) * Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas)) ≤
        (((n + 1 : ℕ) : ℝ) * Bpk * ((n + 1 : ℕ) : ℝ) ^ Capp * Real.exp |smithEnergy bd.meas|) ^ (n + 1) *
          Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_diff (show 0 ≤ (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) by positivity)
      calc (((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) *
            ((((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1))) * Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas))
          = ((((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))) *
              Real.exp ((((n + 1 : ℕ) : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by ring
        _ ≤ ((((n + 1 : ℕ) : ℝ) * Bpk) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (Capp * (n + 1)))) *
              ((Real.exp |smithEnergy bd.meas|) ^ (n + 1) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas)) := h1
        _ = (((n + 1 : ℕ) : ℝ) * Bpk * ((n + 1 : ℕ) : ℝ) ^ Capp * Real.exp |smithEnergy bd.meas|) ^ (n + 1) *
              Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
            conv_rhs => rw [mul_pow, mul_pow, ← pow_mul]
            ring
    refine hstep_exp.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hn1_le_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hbase_le : ((n + 1 : ℕ) : ℝ) * Bpk * ((n + 1 : ℕ) : ℝ) ^ Capp * Real.exp |smithEnergy bd.meas| ≤
        (n : ℝ) ^ (Kexp / 2) := by
      have hn1_le_n2 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hBpk_le : Bpk * Real.exp |smithEnergy bd.meas| ≤ Kconst * (n : ℝ) ^ (2 * Capp + 8) := by
        unfold Bpk Kconst
        have hexp_mul : Real.exp |MU| * Real.exp |smithEnergy bd.meas| ≤ Real.exp (|MU| + |smithEnergy bd.meas| + 1) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hpow4 : (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 ≤ 16 * (n : ℝ) ^ 8 := by
          have h4 : ((n + 1 : ℕ) : ℝ) ^ 4 ≤ ((n : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hn1_le_n2 4
          have h8 : ((n : ℝ) ^ 2) ^ 4 = (n : ℝ) ^ 8 := by ring
          have h16 : (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 = 16 * ((n + 1 : ℕ) : ℝ) ^ 4 := by ring
          linarith
        have hpowC : ((n + 1 : ℕ) : ℝ) ^ Capp ≤ (n : ℝ) ^ (2 * Capp) := by
          have := pow_le_pow_left₀ (by positivity) hn1_le_n2 Capp
          rwa [← pow_mul] at this
        have h1 : Real.exp |MU| * (Cmk * (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ Capp * L)) * Real.exp |smithEnergy bd.meas| =
            (Cmk * (Real.exp |MU| * Real.exp |smithEnergy bd.meas|) * L) * ((2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ Capp) := by ring
        rw [h1]
        have h2 : (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ Capp ≤ 16 * (n : ℝ) ^ (2 * Capp + 8) := by
          have := mul_le_mul hpow4 hpowC (by positivity) (by positivity)
          rw [mul_assoc, ← pow_add, add_comm 8] at this; exact this
        have h3 : Cmk * (Real.exp |MU| * Real.exp |smithEnergy bd.meas|) * L * (16 * (n : ℝ) ^ (2 * Capp + 8)) ≤
            (2 * Cmk * 16 * Real.exp (|MU| + |smithEnergy bd.meas| + 1) * L + 10) * (n : ℝ) ^ (2 * Capp + 8) := by
          have hfac : Cmk * (Real.exp |MU| * Real.exp |smithEnergy bd.meas|) * L * 16 ≤
              2 * Cmk * 16 * Real.exp (|MU| + |smithEnergy bd.meas| + 1) * L + 10 := by
            have hstep := mul_le_mul_of_nonneg_left hexp_mul (show 0 ≤ Cmk * 16 * L by positivity)
            have hnn : 0 ≤ Cmk * 16 * L * Real.exp (|MU| + |smithEnergy bd.meas| + 1) := by positivity
            linarith
          have hmul := mul_le_mul_of_nonneg_right hfac (show 0 ≤ (n : ℝ) ^ (2 * Capp + 8) by positivity)
          linarith
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3
      have hKconst_pos : 0 < Kconst := by unfold Kconst; positivity
      have hge_half : 4 * Capp + 10 ≤ Kexp / 2 := by
        have hlt8 : ((8 * Capp + 20 : ℕ) : ℝ) < (Kexp : ℝ) := by
          push_cast; linarith [hKexp, hKconst_pos]
        have : 8 * Capp + 20 < Kexp := Nat.cast_lt.mp hlt8
        omega
      have hK_le : Kconst ≤ (n : ℝ) ^ (Kexp / 2 - (4 * Capp + 10)) := by
        have hlt_exp : Kconst ≤ ((Kexp / 2 - (4 * Capp + 10) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hge_half]
          have hdiv : ((Kexp : ℝ) - 1) / 2 ≤ ((Kexp / 2 : ℕ) : ℝ) := by
            have : Kexp ≤ 2 * (Kexp / 2) + 1 := by omega
            have : (Kexp : ℝ) ≤ 2 * ((Kexp / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          push_cast at hKexp ⊢
          linarith
        have hpow_ge : ((Kexp / 2 - (4 * Capp + 10) : ℕ) : ℝ) ≤ (n : ℝ) ^ (Kexp / 2 - (4 * Capp + 10)) := by
          exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := Kexp / 2 - (4 * Capp + 10))).le
        exact hlt_exp.trans hpow_ge
      have hpowC : ((n + 1 : ℕ) : ℝ) ^ Capp ≤ (n : ℝ) ^ (2 * Capp) := by
        have := pow_le_pow_left₀ (by positivity) hn1_le_n2 Capp
        rwa [← pow_mul] at this
      calc ((n + 1 : ℕ) : ℝ) * Bpk * ((n + 1 : ℕ) : ℝ) ^ Capp * Real.exp |smithEnergy bd.meas|
          = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ Capp * (Bpk * Real.exp |smithEnergy bd.meas|) := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * Capp) * (Kconst * (n : ℝ) ^ (2 * Capp + 8)) := by
            refine mul_le_mul (mul_le_mul hn1_le_n2 hpowC (by positivity) (by positivity)) hBpk_le (by positivity) (by positivity)
        _ = Kconst * (n : ℝ) ^ (4 * Capp + 10) := by rw [← mul_assoc, mul_comm _ Kconst]; ring
        _ ≤ (n : ℝ) ^ (Kexp / 2 - (4 * Capp + 10)) * (n : ℝ) ^ (4 * Capp + 10) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (n : ℝ) ^ (Kexp / 2) := by rw [← pow_add, Nat.sub_add_cancel hge_half]
    calc (((n + 1 : ℕ) : ℝ) * Bpk * ((n + 1 : ℕ) : ℝ) ^ Capp * Real.exp |smithEnergy bd.meas|) ^ (n + 1)
        ≤ ((n : ℝ) ^ (Kexp / 2)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hbase_le (n + 1)
      _ = (n : ℝ) ^ ((Kexp / 2) * (n + 1)) := by rw [← pow_mul]
      _ ≤ (n : ℝ) ^ (Kexp * n) := by
          apply pow_le_pow_right₀ (by linarith)
          have : (Kexp / 2) * (n + 1) ≤ Kexp * n := by
            have h1 : 2 * (Kexp / 2) ≤ Kexp := Nat.mul_div_le Kexp 2
            nlinarith
          exact this

theorem smith_cor37 (harith : ∀ Q : ℤ[X], Q ≠ 0 → 0 ≤ ∫ x, Real.log |evalR Q x| ∂bd.meas) :
    smithEnergy bd.meas ≤ 0 := by
  have := bd.isProbabilityMeasure
  obtain ⟨C, h36⟩ := bd.smith_prop36
  by_contra hpos
  push Not at hpos
  have hbound : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) / 2) * smithEnergy bd.meas ≤ (C : ℝ) * Real.log (n : ℝ) := by
    intro n hn
    obtain ⟨Q, _, hQ_li, hQ_prod⟩ := h36 n hn
    have hQ_ne : ∀ i : Fin (n + 1), Q i ≠ 0 := fun i hi =>
      hQ_li.ne_zero i (by rw [hi, Polynomial.map_zero])
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (n + 1) => smithNormZ bd.meas a b n (Q i)) Finset.univ_nonempty
    have hpow_le : (smithNormZ bd.meas a b n (Q i0)) ^ (n + 1) ≤
        (n : ℝ) ^ (C * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
      calc (smithNormZ bd.meas a b n (Q i0)) ^ (n + 1)
          = ∏ _i : Fin (n + 1), smithNormZ bd.meas a b n (Q i0) := by simp
        _ ≤ ∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i) :=
            Finset.prod_le_prod₀ (fun _ _ => show 0 ≤ smithNormZ bd.meas a b n (Q i0) from bd.smithNormC_nonneg n (toC (Q i0)))
              fun i _ => hi0 i (Finset.mem_univ i)
        _ ≤ (n : ℝ) ^ (C * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := hQ_prod
    have hnorm_pos : 0 < smithNormZ bd.meas a b n (Q i0) := by
      have hneR : (Q i0).map (Int.castRingHom ℝ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).mpr (hQ_ne i0)
      obtain ⟨x, hxI, hxnot⟩ := ((Set.Ioo_infinite bd.hab).sdiff ((Q i0).map (Int.castRingHom ℝ)).roots.toFinset.finite_toSet).nonempty
      have hev_ne : evalR (Q i0) x ≠ 0 := fun h0 =>
        hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hneR).mpr h0))
      have hevC : (toC (Q i0)).eval (x : ℂ) = ((evalR (Q i0) x : ℝ) : ℂ) := by
        unfold AuxCommon.toC evalR
        have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
        rw [hcomp, ← Polynomial.map_map, show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]; rfl
      have hpt_pos : 0 < (smithWeight bd.meas x) ^ n * ‖(toC (Q i0)).eval (x : ℂ)‖ := by
        rw [hevC, Complex.norm_real, Real.norm_eq_abs]; exact mul_pos (pow_pos (bd.smithWeight_pos x) n) (abs_pos.mpr hev_ne)
      exact hpt_pos.trans_le (bd.le_smithNormC n (toC (Q i0)) ⟨hxI.1.le, hxI.2.le⟩)
    have hlog_norm : Real.log (smithNormZ bd.meas a b n (Q i0)) ≤
        (C : ℝ) * Real.log (n : ℝ) + ((n : ℝ) / 2) * smithEnergy bd.meas := by
      have h1 := Real.log_le_log (pow_pos hnorm_pos (n + 1)) hpow_le
      rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h2 : ((n + 1 : ℕ) : ℝ) * Real.log (smithNormZ bd.meas a b n (Q i0)) ≤
          ((n + 1 : ℕ) : ℝ) * ((C : ℝ) * Real.log (n : ℝ) + ((n : ℝ) / 2) * smithEnergy bd.meas) := by
        have hC_nn : 0 ≤ (C : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg C) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
        push_cast at h1 ⊢
        nlinarith [hpos]
      exact le_of_mul_le_mul_left h2 hn1_pos
    have hnoatom : ∀ c : ℝ, bd.meas {c} = 0 :=
      (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).1
    have hlog_int_all := (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.1
    have hQ_info := integral_log_abs_evalR_eq_sum_roots bd.meas hnoatom hlog_int_all (Q i0) (hQ_ne i0)
    have hU_int : Integrable (smithPot bd.meas) bd.meas := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn bd.smithPot_continuous.continuousOn
      refine Integrable.of_bound bd.smithPot_continuous.aestronglyMeasurable MU ?_
      filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
      exact hMU x hx
    have hae : ∀ᵐ x ∂bd.meas, Real.log |evalR (Q i0) x| ≤
        Real.log (smithNormZ bd.meas a b n (Q i0)) - (n : ℝ) * smithPot bd.meas x := by
      filter_upwards [mem_ae_iff.mpr bd.supp_compl, compl_mem_ae_iff.mpr hQ_info.1] with x hx hxne
      have hevC : (toC (Q i0)).eval (x : ℂ) = ((evalR (Q i0) x : ℝ) : ℂ) := by
        unfold AuxCommon.toC evalR
        have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
        rw [hcomp, ← Polynomial.map_map, show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]; rfl
      have hle := bd.le_smithNormC n (toC (Q i0)) hx
      rw [hevC, Complex.norm_real, Real.norm_eq_abs] at hle
      have hlog := Real.log_le_log (mul_pos (pow_pos (bd.smithWeight_pos x) n) (abs_pos.mpr hxne)) hle
      rw [Real.log_mul (pow_pos (bd.smithWeight_pos x) n).ne' (abs_pos.mpr hxne).ne'] at hlog
      unfold smithWeight at hlog; rw [← Real.exp_nat_mul, Real.log_exp] at hlog
      unfold smithNormZ; linarith
    have hint_le : ∫ x, Real.log |evalR (Q i0) x| ∂bd.meas ≤
        ∫ x, (Real.log (smithNormZ bd.meas a b n (Q i0)) - (n : ℝ) * smithPot bd.meas x) ∂bd.meas :=
      integral_mono_ae hQ_info.2.1 ((integrable_const _).sub (hU_int.const_mul _)) hae
    rw [integral_sub (integrable_const _) (hU_int.const_mul _), integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one,
      one_smul, integral_const_mul] at hint_le
    have h0 := harith (Q i0) (hQ_ne i0)
    change _ ≤ _ - (n : ℝ) * smithEnergy bd.meas at hint_le
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * (C : ℝ) + 2) / smithEnergy bd.meas)
  let n : ℕ := max 2 (N ^ 2 + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have h1 := hbound n hn2
  have hsq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [Real.log_pow]; push_cast; ring
    rw [h2]; linarith [Real.log_le_sub_one_of_pos hpos]
  have hN_lt_sq : (N : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg N)]
    have : N ^ 2 < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact_mod_cast this
  have hgt : (4 * (C : ℝ) + 2) < Real.sqrt (n : ℝ) * smithEnergy bd.meas := by
    have := (div_lt_iff₀ hpos).mp hN
    nlinarith [hpos, hN_lt_sq]
  have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hstep_gt : (2 * (C : ℝ) + 1) * Real.sqrt (n : ℝ) < ((n : ℝ) / 2) * smithEnergy bd.meas := by
    have hmul := mul_lt_mul_of_pos_left hgt (half_pos hsq_pos)
    calc (2 * (C : ℝ) + 1) * Real.sqrt (n : ℝ)
        = Real.sqrt (n : ℝ) / 2 * (4 * (C : ℝ) + 2) := by ring
      _ < Real.sqrt (n : ℝ) / 2 * (Real.sqrt (n : ℝ) * smithEnergy bd.meas) := hmul
      _ = ((n : ℝ) / 2) * smithEnergy bd.meas := by
          conv_rhs => rw [hn_eq]
          ring
  have hC_le : (C : ℝ) * Real.log (n : ℝ) ≤ (2 * (C : ℝ)) * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) C)
    linarith
  linarith

lemma exists_primGcd_fin {k : ℕ} (Q : Fin (k + 1) → ℤ[X]) (hQ : ∀ i, Q i ≠ 0) :
    ∃ (G : ℤ[X]) (P : Fin (k + 1) → ℤ[X]),
      G ≠ 0 ∧ G.IsPrimitive ∧ (∀ i, P i ≠ 0) ∧ (∀ i, Q i = G * P i) ∧
      (∀ d : ℚ[X], (∀ i, d ∣ (P i).map (Int.castRingHom ℚ)) → IsUnit d) := by
  classical
  let gQ : ℚ[X] := (List.finRange (k + 1)).foldl
    (fun acc i => EuclideanDomain.gcd acc ((Q i).map (Int.castRingHom ℚ))) 0
  have hgQ_dvd : ∀ i : Fin (k + 1), gQ ∣ (Q i).map (Int.castRingHom ℚ) := by
    have haux : ∀ (L : List (Fin (k + 1))) (init : ℚ[X]),
        (L.foldl (fun acc i => EuclideanDomain.gcd acc ((Q i).map (Int.castRingHom ℚ))) init ∣ init) ∧
        (∀ i ∈ L, L.foldl (fun acc j => EuclideanDomain.gcd acc ((Q j).map (Int.castRingHom ℚ))) init ∣
          (Q i).map (Int.castRingHom ℚ)) := by
      intro L
      induction L with
      | nil => intro init; exact ⟨dvd_rfl, fun _ h => by cases h⟩
      | cons a L ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨hd1, hd2⟩ := ih (EuclideanDomain.gcd init ((Q a).map (Int.castRingHom ℚ)))
        refine ⟨hd1.trans (EuclideanDomain.gcd_dvd_left _ _), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hd1.trans (EuclideanDomain.gcd_dvd_right _ _)
        · exact hd2 i hi'
    intro i
    exact (haux (List.finRange (k + 1)) 0).2 i (List.mem_finRange i)
  have hdvd_gQ : ∀ d : ℚ[X], (∀ i, d ∣ (Q i).map (Int.castRingHom ℚ)) → d ∣ gQ := by
    intro d hd
    have haux : ∀ (L : List (Fin (k + 1))) (init : ℚ[X]),
        d ∣ init → d ∣ L.foldl (fun acc i => EuclideanDomain.gcd acc ((Q i).map (Int.castRingHom ℚ))) init := by
      intro L
      induction L with
      | nil => intro _ h; exact h
      | cons a L ih =>
        intro init hinit
        simp only [List.foldl_cons]
        exact ih _ (EuclideanDomain.dvd_gcd hinit (hd a))
    exact haux (List.finRange (k + 1)) 0 (dvd_zero d)
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    have h := hgQ_dvd 0; rw [h0, zero_dvd_iff] at h
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr (hQ 0) h
  let den : ℕ := gQ.support.prod fun j => (gQ.coeff j).den
  have hden_pos : 0 < den := Finset.prod_pos fun j _ => (gQ.coeff j).pos
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  let gZ : ℤ[X] := ∑ j ∈ gQ.support, Polynomial.C (((den : ℚ) * gQ.coeff j).num) * Polynomial.X ^ j
  have hgZ_map : gZ.map (Int.castRingHom ℚ) = Polynomial.C (den : ℚ) * gQ := by
    ext j
    simp only [gZ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Int.coe_castRingHom]
    by_cases hj : j ∈ gQ.support
    · simp only [hj, ite_true]
      rcases Finset.dvd_prod_of_mem (fun r => (gQ.coeff r).den) hj with ⟨m, hm⟩
      have hdn : ((gQ.coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gQ.coeff j).pos.ne'
      have hval : (den : ℚ) * gQ.coeff j = (((m : ℤ) * (gQ.coeff j).num : ℤ) : ℚ) := by
        have hnd : ((gQ.coeff j).den : ℚ) * gQ.coeff j = ((gQ.coeff j).num : ℚ) := by
          conv_lhs => rhs; rw [← Rat.num_div_den (gQ.coeff j)]
          exact mul_div_cancel₀ _ hdn
        dsimp only [den]
        rw [hm, Nat.cast_mul, mul_comm ((gQ.coeff j).den : ℚ), mul_assoc, hnd]; push_cast; ring
      rw [hval, Rat.num_intCast]
    · simp only [hj, ite_false, Polynomial.notMem_support_iff.mp hj, mul_zero]
  have hgZ_ne : gZ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hgZ_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hden_ne) hgQ_ne hgZ_map.symm
  let G : ℤ[X] := gZ.primPart
  have hG_prim : G.IsPrimitive := Polynomial.isPrimitive_primPart gZ
  have hG_ne : G ≠ 0 := by
    intro h0; apply hgZ_ne; dsimp only [G] at h0; rw [gZ.eq_C_content_mul_primPart, h0, mul_zero]
  have hG_assoc_gQ : Associated (G.map (Int.castRingHom ℚ)) gQ := by
    have hcont_ne : (gZ.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt Polynomial.content_eq_zero_iff.mp hgZ_ne)
    have hu : IsUnit (Polynomial.C ((gZ.content : ℚ) / (den : ℚ))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero hcont_ne hden_ne))
    refine ⟨hu.unit, ?_⟩
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) gZ.eq_C_content_mul_primPart.symm
    rw [Polynomial.map_mul, Polynomial.map_C, hgZ_map] at h1
    simp only [IsUnit.unit_spec, Int.coe_castRingHom] at h1 ⊢
    rw [mul_comm, show Polynomial.C ((gZ.content : ℚ) / (den : ℚ)) = Polynomial.C (den : ℚ)⁻¹ * Polynomial.C (gZ.content : ℚ) by
      rw [← map_mul, div_eq_inv_mul], mul_assoc, h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hden_ne, map_one, one_mul]
  have hG_dvd_Z : ∀ i : Fin (k + 1), G ∣ Q i := by
    intro i
    have hQ_dvd : G.map (Int.castRingHom ℚ) ∣ (Q i).map (Int.castRingHom ℚ) :=
      hG_assoc_gQ.dvd_iff_dvd_left.mpr (hgQ_dvd i)
    rw [← algebraMap_int_eq] at hQ_dvd
    exact (hG_prim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)).mpr hQ_dvd
  choose P hP_eq using hG_dvd_Z
  refine ⟨G, P, hG_ne, hG_prim, fun i h0 => hQ i (by rw [hP_eq i, h0, mul_zero]), hP_eq, ?_⟩
  intro d hd
  have hd_mul : ∀ i, d * G.map (Int.castRingHom ℚ) ∣ (Q i).map (Int.castRingHom ℚ) := by
    intro i; rw [hP_eq i, Polynomial.map_mul, mul_comm (G.map _)]
    exact mul_dvd_mul_right (hd i) _
  have hd_gQ : d * G.map (Int.castRingHom ℚ) ∣ gQ := hdvd_gQ _ hd_mul
  have hd_G : d * G.map (Int.castRingHom ℚ) ∣ G.map (Int.castRingHom ℚ) :=
    hG_assoc_gQ.dvd_iff_dvd_right.mpr hd_gQ
  rcases hd_G with ⟨u, hu⟩
  have hG_map_ne : G.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hG_ne
  have hdu : d * u = 1 := by
    apply mul_right_cancel₀ hG_map_ne
    rw [one_mul]; linear_combination -hu
  exact isUnit_iff_exists_inv.mpr ⟨u, hdu⟩

theorem smith_lemma38 :
    ∃ C : ℕ, ∀ (k m n : ℕ) (Q : Fin (m + 1) → ℤ[X]) (G : ℤ[X]) (P : Fin (k + 1) → ℤ[X]),
      (hkm : k ≤ m) → m ≤ n → 2 ≤ n →
      (∀ i, (Q i).natDegree ≤ n) →
      LinearIndependent ℚ (fun i : Fin (m + 1) => (Q i).map (Int.castRingHom ℚ)) →
      (∀ i j : Fin (m + 1), i ≤ j → smithNormZ bd.meas a b n (Q i) ≤ smithNormZ bd.meas a b n (Q j)) →
      G ≠ 0 → G.IsPrimitive → (0 ≤ ∫ x, Real.log |evalR G x| ∂bd.meas) →
      (∀ i : Fin (k + 1), Q ⟨i.val, by omega⟩ = G * P i) →
      (∀ i : Fin (k + 1), P i ≠ 0) →
      (∀ d : ℚ[X], (∀ i : Fin (k + 1), d ∣ (P i).map (Int.castRingHom ℚ)) → IsUnit d) →
      Finset.univ.sup (fun i : Fin (k + 1) => (P i).natDegree) = m →
      (((n : ℝ) ^ (C * n))⁻¹ * Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)) ≤
        ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i) := by
  classical
  obtain ⟨Cmk, hCmk_ge1, hmark⟩ := bd.markov_div_root
  let Kconst : ℝ := 12 * Cmk * 16 + 10
  obtain ⟨K_M, hK_M⟩ := exists_nat_gt Kconst
  obtain ⟨L_I, hL_I⟩ := exists_nat_gt (Real.exp |smithEnergy bd.meas|)
  let Kexp : ℕ := 2 + (K_M + 8) + L_I
  refine ⟨Kexp, fun k m n Q G P hkm hmn hn hQdeg hQli hQsort hG0 hGprim hGint hQP hPne hPcop hPmax => ?_⟩
  obtain ⟨bcoeff, hb_le, hQsf_deg, hQsf_sf⟩ := exists_squarefree_lincomb P hPne hPcop
  rw [hPmax] at hQsf_deg
  let Qsf : ℤ[X] := P (Fin.last k) + ∑ i : Fin k, Polynomial.C (bcoeff i : ℤ) * P i.castSucc
  have hQsf_G_eq : Qsf * G = Q ⟨k, by omega⟩ + ∑ i : Fin k, Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩ := by
    unfold Qsf
    rw [add_mul, Finset.sum_mul]
    congr 1
    · rw [mul_comm, ← hQP (Fin.last k)]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, mul_comm (P i.castSucc) G, ← hQP i.castSucc]; rfl
  have hQsf_G_norm : smithNormZ bd.meas a b n (Qsf * G) ≤ (1 + 2 * (k : ℝ) * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by
    unfold smithNormZ
    rw [hQsf_G_eq, AuxCommon.toC, Polynomial.map_add, Polynomial.map_sum]
    refine (bd.smithNormC_add_le n _ _).trans ?_
    have hsum : smithNormC bd.meas a b n (∑ i : Fin k, (Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ)) ≤
        (2 * (k : ℝ) * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by
      refine (bd.smithNormC_sum_le Finset.univ n _).trans ?_
      have heach : ∀ i : Fin k, smithNormC bd.meas a b n ((Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ)) ≤
          (2 * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by
        intro i
        rw [Polynomial.map_mul, Polynomial.map_C, bd.smithNormC_C_mul]
        have hbn : ‖((bcoeff i : ℤ) : ℂ)‖ ≤ 2 * (m : ℝ) := by
          rw [Complex.norm_intCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (hb_le i).trans (by rw [hPmax])
        have hqle := hQsort ⟨i.val, by omega⟩ ⟨k, by omega⟩ (by show i.val ≤ k; omega)
        exact mul_le_mul hbn hqle (bd.smithNormC_nonneg n _) (by positivity)
      calc ∑ i : Fin k, smithNormC bd.meas a b n ((Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ))
          ≤ ∑ _i : Fin k, ((2 * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩)) := Finset.sum_le_sum fun i _ => heach i
        _ = (2 * (k : ℝ) * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by simp; ring
    have htot := add_le_add_left hsum (smithNormC bd.meas a b n (toC (Q ⟨k, by omega⟩)))
    unfold smithNormZ at htot
    unfold AuxCommon.toC at htot ⊢
    linarith [htot]
  have hex_H : ∃ H : Fin m → ℤ[X],
      (∀ j, (H j).natDegree < m ∨ H j = 0) ∧
      (∀ j r : Fin m, (H j).coeff r.val % 2 = if j = r then 1 else 0) ∧
      (∀ j : Fin m, smithNormZ bd.meas a b n (H j * G) ≤
        (4 * (m : ℝ) ^ 2 * Cmk * (2 * (n : ℝ)) ^ 4 * (1 + 2 * (k : ℝ) * (m : ℝ))) *
          smithNormZ bd.meas a b n (Q ⟨k, by omega⟩)) := by
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hQsf0 : Qsf ≠ 0 := by intro h; change Qsf.natDegree = m at hQsf_deg; rw [h, natDegree_zero] at hQsf_deg; omega
    have hQsf_sep : (toC Qsf).Separable := by
      rw [AuxCommon.toC_eq_map_rat]; exact (PerfectField.separable_iff_squarefree.mpr hQsf_sf).map
    have hcard : (toC Qsf).roots.toFinset.card = Qsf.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQsf_sep), AuxCommon.card_roots_toC]
    let e := (toC Qsf).roots.toFinset.equivFinOfCardEq hcard
    let α : Fin Qsf.natDegree → ℂ := fun i => (e.symm i).1
    have hα_inj : Function.Injective α := fun i j hij => e.symm.injective (Subtype.ext hij)
    have hα_root : ∀ i, (toC Qsf).eval (α i) = 0 := fun i =>
      (Polynomial.mem_roots (AuxCommon.toC_ne_zero hQsf0)).mp (Multiset.mem_toFinset.mp (e.symm i).2)
    have heach_j : ∀ j : Fin m, ∃ H : ℤ[X],
        (H.natDegree < m ∨ H = 0) ∧
        (∀ r : Fin m, H.coeff r.val % 2 = if j = r then 1 else 0) ∧
        smithNormZ bd.meas a b n (H * G) ≤
          (4 * (m : ℝ) ^ 2 * Cmk * (2 * (n : ℝ)) ^ 4 * (1 + 2 * (k : ℝ) * (m : ℝ))) *
            smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by
      intro j
      let Pj : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ j.val
      have hPj_deg : Pj.natDegree < Qsf.natDegree ∨ Pj = 0 := by
        left; rw [hQsf_deg]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.is_lt
      obtain ⟨β, Rj, hRj_deg, hβ_sum, hpoly_eq⟩ := smith_thm32 hQsf_sf (by omega) hα_inj hα_root Pj hPj_deg
      let Hj : ℤ[X] := Polynomial.X ^ j.val - Polynomial.C 2 * Rj
      refine ⟨Hj, ?_, ?_, ?_⟩
      · by_cases h0 : Hj = 0
        · exact Or.inr h0
        · left
          refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · rw [Polynomial.natDegree_X_pow]; exact j.is_lt
          · rcases hRj_deg with hd | rfl
            · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hQsf_deg ▸ hd)
            · simp; omega
      · intro r
        simp only [Hj, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
        by_cases hjr : j = r
        · subst hjr; simp [Int.sub_emod]
        · have hne : r.val ≠ j.val := fun h => hjr (Fin.ext h.symm)
          simp [hjr, hne]
      ·
        have hHj_eq : toC (Hj * G) =
            ∑ i : Fin Qsf.natDegree, Polynomial.C (2 * β i) * ((toC (Qsf * G)) /ₘ (Polynomial.X - Polynomial.C (α i))) := by
          have h2eq : toC Hj = Polynomial.C (2 : ℂ) * (Pj.map Complex.ofRealHom - toC Rj) := by
            unfold Hj Pj AuxCommon.toC
            simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
              Polynomial.map_X, Complex.ofRealHom_eq_coe, Int.coe_castRingHom]
            rw [mul_sub, ← mul_assoc, ← map_mul]; norm_num
          have hsum_2 : toC Hj = ∑ i : Fin Qsf.natDegree, Polynomial.C (2 * β i) * ((toC Qsf) /ₘ (Polynomial.X - Polynomial.C (α i))) := by
            rw [h2eq, show Pj.map Complex.ofRealHom - toC Rj = ∑ i, Polynomial.C (β i) * ((toC Qsf) /ₘ (Polynomial.X - Polynomial.C (α i))) by
              linear_combination hpoly_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul]
          have hdiv_G : ∀ i : Fin Qsf.natDegree,
              ((toC Qsf) /ₘ (Polynomial.X - Polynomial.C (α i))) * toC G =
                (toC (Qsf * G)) /ₘ (Polynomial.X - Polynomial.C (α i)) := by
            intro i
            have hmon := Polynomial.monic_X_sub_C (α i)
            have h1 : toC Qsf = (Polynomial.X - Polynomial.C (α i)) * ((toC Qsf) /ₘ (Polynomial.X - Polynomial.C (α i))) := by
              have hrem : (toC Qsf) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
                rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
              have h := (Polynomial.modByMonic_add_div (toC Qsf) (Polynomial.X - Polynomial.C (α i))).symm
              rwa [hrem, zero_add] at h
            have h2 : toC (Qsf * G) = (Polynomial.X - Polynomial.C (α i)) * (((toC Qsf) /ₘ (Polynomial.X - Polynomial.C (α i))) * toC G) := by
              unfold AuxCommon.toC; rw [Polynomial.map_mul, ← mul_assoc]; congr 1
            rw [h2, Polynomial.mul_divByMonic_cancel_left _ hmon]
          unfold AuxCommon.toC at hsum_2 hdiv_G ⊢
          rw [Polynomial.map_mul, hsum_2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hdiv_G i]
        unfold smithNormZ
        rw [hHj_eq]
        refine (bd.smithNormC_sum_le Finset.univ n _).trans ?_
        have hdeg_QG : (toC (Qsf * G)).natDegree ≤ n := by
          rw [AuxCommon.natDegree_toC, hQsf_G_eq]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (hQdeg _) ?_)
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (hQdeg _)⟩
        have heach_i : ∀ i : Fin Qsf.natDegree,
            smithNormC bd.meas a b n (Polynomial.C (2 * β i) * ((toC (Qsf * G)) /ₘ (Polynomial.X - Polynomial.C (α i)))) ≤
              2 * ‖β i‖ * (Cmk * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n (Qsf * G)) := by
          intro i
          rw [bd.smithNormC_C_mul, norm_mul, Complex.norm_ofNat]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrt : (toC (Qsf * G)).eval (α i) = 0 := by
            unfold AuxCommon.toC; rw [Polynomial.map_mul, Polynomial.eval_mul, hα_root i, zero_mul]
          have hm := hmark n n (toC (Qsf * G)) (α i) (by omega) hdeg_QG hrt
          simpa [max_self, smithNormZ] using hm
        calc ∑ i : Fin Qsf.natDegree, smithNormC bd.meas a b n (Polynomial.C (2 * β i) * ((toC (Qsf * G)) /ₘ (Polynomial.X - Polynomial.C (α i))))
            ≤ ∑ i : Fin Qsf.natDegree, (2 * ‖β i‖ * (Cmk * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n (Qsf * G))) :=
              Finset.sum_le_sum fun i _ => heach_i i
          _ = (2 * ∑ i : Fin Qsf.natDegree, ‖β i‖) * (Cmk * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n (Qsf * G)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ (4 * (m : ℝ) ^ 2) * (Cmk * (2 * (n : ℝ)) ^ 4 * ((1 + 2 * (k : ℝ) * (m : ℝ)) * smithNormZ bd.meas a b n (Q ⟨k, by omega⟩))) := by
              have hβ2 : 2 * ∑ i : Fin Qsf.natDegree, ‖β i‖ ≤ 4 * (m : ℝ) ^ 2 := by
                have hβ_le : ∑ i : Fin Qsf.natDegree, ‖β i‖ ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) :=
                  hβ_sum.trans_eq (by rw [hQsf_deg])
                have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
                  have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
                  have hle : (m : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg m) h1
                  exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg m)])
                nlinarith [Nat.cast_nonneg (α := ℝ) m]
              exact mul_le_mul hβ2 (mul_le_mul_of_nonneg_left hQsf_G_norm (by positivity))
                (mul_nonneg (by positivity) (bd.smithNormC_nonneg n _)) (by positivity)
          _ = (4 * (m : ℝ) ^ 2 * Cmk * (2 * (n : ℝ)) ^ 4 * (1 + 2 * (k : ℝ) * (m : ℝ))) *
                smithNormZ bd.meas a b n (Q ⟨k, by omega⟩) := by ring
    choose H hH_deg hH_mod hH_norm using heach_j
    exact ⟨H, hH_deg, hH_mod, hH_norm⟩
  obtain ⟨H, hH_deg, hH_mod, hH_norm⟩ := hex_H
  have hP_li : LinearIndependent ℚ (fun i : Fin (k + 1) => (P i).map (Int.castRingHom ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hQ0 : ∑ i : Fin (m + 1), (if h : i.val < k + 1 then c ⟨i.val, h⟩ else 0) • (Q i).map (Int.castRingHom ℚ) = 0 := by
      have hG_mul : (G.map (Int.castRingHom ℚ)) * ∑ i : Fin (k + 1), c i • (P i).map (Int.castRingHom ℚ) = 0 := by
        rw [hc, mul_zero]
      rw [Finset.mul_sum] at hG_mul
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 1) => i.val < k + 1)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ i.val < k + 1),
          (if h : i.val < k + 1 then c ⟨i.val, h⟩ else 0) • (Q i).map (Int.castRingHom ℚ) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp only [(Finset.mem_filter.mp hi).2, dite_false, zero_smul]
      rw [hzero, add_zero]
      rw [← hG_mul]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.is_lt⟩, Fin.ext rfl⟩
      · intro i hi
        have hlt : i.val < k + 1 := (Finset.mem_filter.mp hi).2
        simp only [hlt, dite_true]
        have hq : Q i = G * P ⟨i.val, hlt⟩ := hQP ⟨i.val, hlt⟩
        rw [hq, Polynomial.map_mul, mul_smul_comm]
    intro i
    have hi := Fintype.linearIndependent_iff.mp hQli _ hQ0 ⟨i.val, by omega⟩
    simpa [i.is_lt] using hi
  have hH_li : LinearIndependent ℚ (fun j : Fin m => (H j).map (Int.castRingHom ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex_nz : ∃ j, c j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    let den : ℕ := Finset.univ.prod fun j : Fin m => (c j).den
    have hden_pos : 0 < den := Finset.prod_pos fun j _ => (c j).pos
    let d0 : Fin m → ℤ := fun j => ((den : ℚ) * c j).num
    have hd0_eq : ∀ j : Fin m, (d0 j : ℚ) = (den : ℚ) * c j := by
      intro j
      rcases Finset.dvd_prod_of_mem (fun r : Fin m => (c r).den) (Finset.mem_univ j) with ⟨q, hq⟩
      have hdn : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
      have hval : (den : ℚ) * c j = (((q : ℤ) * (c j).num : ℤ) : ℚ) := by
        have hnd : ((c j).den : ℚ) * c j = ((c j).num : ℚ) := by
          conv_lhs => rhs; rw [← Rat.num_div_den (c j)]
          exact mul_div_cancel₀ _ hdn
        dsimp only [den]
        rw [hq, Nat.cast_mul, mul_comm ((c j).den : ℚ), mul_assoc, hnd]; push_cast; ring
      simp only [d0, hval, Rat.num_intCast]
    have hd0_ne : ∃ j, d0 j ≠ 0 := by
      obtain ⟨j, hj⟩ := hex_nz
      refine ⟨j, fun h0 => hj ?_⟩
      have := hd0_eq j; rw [h0, Int.cast_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (Nat.cast_ne_zero.mpr hden_pos.ne')
    have hd0_sum : ∑ j : Fin m, Polynomial.C (d0 j) * H j = 0 := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
      rw [Polynomial.map_zero, Polynomial.map_sum]
      have h1 := congrArg (fun p : ℚ[X] => Polynomial.C (den : ℚ) * p) hc
      rw [mul_zero, Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hd0_eq j, map_mul,
        mul_assoc, Polynomial.smul_eq_C_mul]
    have hno_int_rel : ∀ s : ℕ, ∀ d : Fin m → ℤ, (∑ j : Fin m, (d j).natAbs) = s →
        (∃ j, d j ≠ 0) → (∑ j : Fin m, Polynomial.C (d j) * H j = 0) → False := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro d hs hd_ne hd_sum
        by_cases hall_even : ∀ j : Fin m, d j % 2 = 0
        · let d' : Fin m → ℤ := fun j => d j / 2
          have hd_eq : ∀ j, d j = 2 * d' j := fun j => by dsimp only [d']; have := hall_even j; omega
          have hd'_sum : ∑ j : Fin m, Polynomial.C (d' j) * H j = 0 := by
            have h2 : Polynomial.C (2 : ℤ) * ∑ j : Fin m, Polynomial.C (d' j) * H j = 0 := by
              rw [Finset.mul_sum, ← hd_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul, hd_eq j]
            exact (mul_eq_zero.mp h2).resolve_left (Polynomial.C_ne_zero.mpr (by norm_num))
          have hd'_ne : ∃ j, d' j ≠ 0 := by
            obtain ⟨j, hj⟩ := hd_ne; exact ⟨j, fun h0 => hj (by rw [hd_eq j, h0, mul_zero])⟩
          have hs_lt : (∑ j : Fin m, (d' j).natAbs) < s := by
            rw [← hs]
            refine Finset.sum_lt_sum (fun j _ => by have := hd_eq j; omega) ?_
            obtain ⟨j, hj⟩ := hd_ne
            exact ⟨j, Finset.mem_univ j, by have := hd_eq j; omega⟩
          exact ih _ hs_lt d' rfl hd'_ne hd'_sum
        · push Not at hall_even
          obtain ⟨r, hr_odd⟩ := hall_even
          have hcoeff0 := congrArg (fun p : ℤ[X] => p.coeff r.val % 2) hd_sum
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
            Int.zero_emod] at hcoeff0
          have hmod_sum : (∑ j : Fin m, d j * (H j).coeff r.val) % 2 = d r % 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Int.add_emod,
              Int.mul_emod, hH_mod r r]
            simp only [ite_true, mul_one, Int.emod_emod]
            have hrest : (∑ j ∈ Finset.univ.erase r, d j * (H j).coeff r.val) % 2 = 0 := by
              have hdvd2 : (2 : ℤ) ∣ ∑ j ∈ Finset.univ.erase r, d j * (H j).coeff r.val :=
                Finset.dvd_sum fun j hj => by
                  have h0 : (H j).coeff r.val % 2 = 0 := by
                    rw [hH_mod j r]; simp only [Finset.ne_of_mem_erase hj, ite_false]
                  exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h0) _
              exact Int.emod_eq_zero_of_dvd hdvd2
            rw [hrest, add_zero, Int.emod_emod]
          rw [hmod_sum] at hcoeff0
          exact hr_odd hcoeff0
    exact hno_int_rel _ d0 rfl hd0_ne hd0_sum
  let Vm : Submodule ℚ ℚ[X] := Polynomial.degreeLT ℚ (m + 1)
  have hP_mem : ∀ i : Fin (k + 1), (P i).map (Int.castRingHom ℚ) ∈ Vm := fun i => by
    rw [Polynomial.mem_degreeLT]
    have hle : (P i).natDegree ≤ m := by rw [← hPmax]; exact Finset.le_sup (f := fun i : Fin (k + 1) => (P i).natDegree) (Finset.mem_univ i)
    exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (Polynomial.natDegree_map_le.trans hle))).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  have hH_mem : ∀ j : Fin m, (H j).map (Int.castRingHom ℚ) ∈ Vm := fun j => by
    rw [Polynomial.mem_degreeLT]
    rcases hH_deg j with hlt | h0
    · exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
        (Polynomial.natDegree_map_le.trans hlt.le))).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    · rw [h0, Polynomial.map_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  let PV : Fin (k + 1) → Vm := fun i => ⟨(P i).map (Int.castRingHom ℚ), hP_mem i⟩
  let HV : Fin m → Vm := fun j => ⟨(H j).map (Int.castRingHom ℚ), hH_mem j⟩
  have hPV_li : LinearIndependent ℚ PV := hP_li.of_comp Vm.subtype
  have hHV_li : LinearIndependent ℚ HV := hH_li.of_comp Vm.subtype
  have hVm_dim : Module.finrank ℚ Vm = m + 1 :=
    (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℚ (m + 1))).trans (Fintype.card_fin (m + 1))
  have hspan_top : Submodule.span ℚ (Set.range PV ∪ Set.range HV) = ⊤ := by
    let Vm1 : Submodule ℚ Vm := Submodule.span ℚ (Set.range HV)
    have hVm1_dim : Module.finrank ℚ Vm1 = m := by rw [finrank_span_eq_card hHV_li, Fintype.card_fin]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : Fin (k + 1) => (P i).natDegree)
    have hPV_i0_not : PV i0 ∉ Vm1 := by
      intro hmem
      have hsub_deg : ∀ v ∈ Vm1, v.1.degree < (m : ℕ) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          rcases hH_deg j with hlt | h0
          · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Polynomial.natDegree_map_le.trans_lt hlt))
          · rw [show (HV j).1 = 0 by simp [HV, h0], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Submodule.coe_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · intro x y _ _ hx hy; exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hx hy)
        · intro c x _ hx; exact (Polynomial.degree_smul_le _ _).trans_lt hx
      have hlt := hsub_deg (PV i0) hmem
      have hdeg_eq : (PV i0).1.degree = (m : ℕ) := by
        rw [Polynomial.degree_eq_natDegree ((Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr (hPne i0)),
          Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
        exact congrArg Nat.cast (hi0.symm.trans hPmax)
      rw [hdeg_eq] at hlt; exact lt_irrefl _ hlt
    have hgt : Module.finrank ℚ Vm1 < Module.finrank ℚ (Submodule.span ℚ (Set.range PV ∪ Set.range HV)) := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
      · exact Submodule.span_mono Set.subset_union_right
      · intro heq; apply hPV_i0_not; rw [heq]; exact Submodule.subset_span (Or.inl ⟨i0, rfl⟩)
    have hle : Module.finrank ℚ (Submodule.span ℚ (Set.range PV ∪ Set.range HV)) ≤ m + 1 :=
      hVm_dim ▸ Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hPV_liOn : LinearIndepOn ℚ id (Set.range PV) := by
    change LinearIndependent ℚ (fun x : Set.range PV => (x : Vm))
    have hcomp := hPV_li.comp (Equiv.ofInjective PV hPV_li.injective).symm
      (Equiv.ofInjective PV hPV_li.injective).symm.injective
    convert hcomp using 1
    funext x
    change (x : Vm) = PV ((Equiv.ofInjective PV hPV_li.injective).symm x)
    exact (congrArg Subtype.val ((Equiv.ofInjective PV hPV_li.injective).apply_symm_apply x)).symm
  have hsub_u : Set.range PV ⊆ Set.range PV ∪ Set.range HV := Set.subset_union_left
  let Bset : Set Vm := hPV_liOn.extend hsub_u
  have hPV_sub_B : Set.range PV ⊆ Bset := hPV_liOn.subset_extend hsub_u
  have hB_sub_union : Bset ⊆ Set.range PV ∪ Set.range HV := hPV_liOn.extend_subset hsub_u
  have hB_span : Submodule.span ℚ Bset = ⊤ := (hPV_liOn.span_extend_eq_span hsub_u).trans hspan_top
  have hB_li : LinearIndependent ℚ (Subtype.val : Bset → Vm) := hPV_liOn.linearIndepOn_extend hsub_u
  have hB_card_eq : Bset.ncard = m + 1 := by
    have : Finite Bset := Set.Finite.to_subtype ((Set.finite_range PV).union (Set.finite_range HV) |>.subset hB_sub_union)
    have : Fintype Bset := Fintype.ofFinite Bset
    have hbas : Module.Basis Bset ℚ Vm := Module.Basis.mk hB_li (by rw [Subtype.range_coe, hB_span])
    have h1 := Module.finrank_eq_card_basis hbas
    rw [hVm_dim] at h1
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; omega
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => HV j ∈ Bset ∧ HV j ∉ Set.range PV)
  have hS_img : HV '' (S : Set (Fin m)) = Bset \ Set.range PV := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨hj1, hj2⟩
    · rintro ⟨hvB, hvNotP⟩
      rcases hB_sub_union hvB with hvP | ⟨j, rfl⟩
      · exact (hvNotP hvP).elim
      · exact ⟨j, ⟨hvB, hvNotP⟩, rfl⟩
  have hS_card : S.card = m - k := by
    have hB_fin : Bset.Finite := ((Set.finite_range PV).union (Set.finite_range HV)).subset hB_sub_union
    have h1 : (Bset \ Set.range PV).ncard + (Set.range PV).ncard = Bset.ncard := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_left (hB_fin.subset Set.sdiff_subset) (Set.finite_range PV),
        Set.sdiff_union_of_subset hPV_sub_B]
    have h2 : (Set.range PV).ncard = k + 1 := by
      rw [Set.ncard_range_of_injective hPV_li.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h3 : (HV '' (S : Set (Fin m))).ncard = S.card := by
      rw [Set.ncard_image_of_injective _ hHV_li.injective, Set.ncard_coe_finset]
    rw [← h3, hS_img]
    omega
  let eS : Fin (m - k) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let F : Fin (m + 1) → ℤ[X] := fun i =>
    if h : i.val < k + 1 then P ⟨i.val, h⟩ else H (eS ⟨i.val - (k + 1), by omega⟩).1
  have hF_deg : ∀ i : Fin (m + 1), (F i).natDegree ≤ m := by
    intro i; unfold F; split_ifs with h
    · exact (Finset.le_sup (f := fun j : Fin (k + 1) => (P j).natDegree) (Finset.mem_univ _)).trans_eq hPmax
    · rcases hH_deg _ with hlt | h0; exact hlt.le; rw [h0, natDegree_zero]; exact Nat.zero_le _
  have hF_li : LinearIndependent ℚ (fun i : Fin (m + 1) => (F i).map (Int.castRingHom ℚ)) := by
    let fB : Fin (m + 1) → Bset := fun i =>
      if h : i.val < k + 1 then ⟨PV ⟨i.val, h⟩, hPV_sub_B ⟨_, rfl⟩⟩
      else ⟨HV (eS ⟨i.val - (k + 1), by omega⟩).1, (Finset.mem_filter.mp (eS ⟨i.val - (k + 1), by omega⟩).2).2.1⟩
    have hfB_inj : Function.Injective fB := by
      intro i1 i2 heq
      have hval := congrArg Subtype.val heq
      unfold fB at hval
      split_ifs at hval with h1 h2 h2
      · have := hPV_li.injective hval; exact Fin.ext (Fin.mk.inj this)
      · exact ((Finset.mem_filter.mp (eS _).2).2.2 ⟨⟨i1.val, h1⟩, hval⟩).elim
      · exact ((Finset.mem_filter.mp (eS _).2).2.2 ⟨⟨i2.val, h2⟩, hval.symm⟩).elim
      · have h1' := hHV_li.injective hval
        have h2' := eS.injective (Subtype.ext h1')
        have h3' : i1.val - (k + 1) = i2.val - (k + 1) := Fin.mk.inj h2'
        exact Fin.ext (by omega)
    have hcomp := (hB_li.comp fB hfB_inj).map' Vm.subtype (Submodule.ker_subtype Vm)
    convert hcomp using 1
    funext i
    simp only [F, fB, Function.comp_apply, Submodule.coe_subtype]
    split_ifs <;> rfl
  have h35 := bd.smith_prop35 n m G hG0 hGint F hF_deg hF_li
  let Mfac : ℝ := 4 * (m : ℝ) ^ 2 * Cmk * (2 * (n : ℝ)) ^ 4 * (1 + 2 * (k : ℝ) * (m : ℝ))
  have hprod_F_le : (∏ i : Fin (m + 1), smithNormZ bd.meas a b n (F i * G)) ≤
      (Mfac ^ (m - k)) * ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i) := by
    have hsplit_Q : ∀ i : Fin (m + 1), smithNormZ bd.meas a b n (F i * G) ≤
        (if i.val < k + 1 then 1 else Mfac) * smithNormZ bd.meas a b n (Q i) := by
      intro i
      unfold F
      split_ifs with h
      · rw [one_mul, mul_comm, ← hQP ⟨i.val, h⟩]
      · have h1 := hH_norm (eS ⟨i.val - (k + 1), by omega⟩).1
        have h2 := hQsort ⟨k, by omega⟩ i (by show k ≤ i.val; omega)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (F i * G)
        ≤ ∏ i : Fin (m + 1), ((if i.val < k + 1 then (1 : ℝ) else Mfac) * smithNormZ bd.meas a b n (Q i)) :=
          Finset.prod_le_prod₀ (fun i _ => show 0 ≤ smithNormZ bd.meas a b n (F i * G) from bd.smithNormC_nonneg n _) fun i _ => hsplit_Q i
      _ = (∏ i : Fin (m + 1), (if i.val < k + 1 then (1 : ℝ) else Mfac)) *
            ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i) := Finset.prod_mul_distrib
      _ = (Mfac ^ (m - k)) * ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i) := by
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (m + 1) => i.val < k + 1)]
          have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < k + 1),
              (if i.val < k + 1 then (1 : ℝ) else Mfac) = 1 :=
            Finset.prod_eq_one fun i hi => by simp only [(Finset.mem_filter.mp hi).2, ite_true]
          have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ i.val < k + 1),
              (if i.val < k + 1 then (1 : ℝ) else Mfac) = Mfac ^ (m - k) := by
            have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ i.val < k + 1),
                (if i.val < k + 1 then (1 : ℝ) else Mfac) = Mfac := fun i hi => by
              simp only [(Finset.mem_filter.mp hi).2, ite_false]
            rw [Finset.prod_congr rfl heq, Finset.prod_const]
            congr 1
            have hcard_f : (Finset.univ.filter (fun i : Fin (m + 1) => ¬ i.val < k + 1)).card = m - k := by
              have hbij : (Finset.univ.filter (fun i : Fin (m + 1) => ¬ i.val < k + 1)).card = (Finset.Ico (k + 1) (m + 1)).card := by
                refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
                · intro i hi; exact Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp hi).2, i.is_lt⟩
                · intro _ _ _ _ h; exact Fin.ext h
                · intro r hr; exact ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hr).1⟩, rfl⟩
              rw [hbij, Nat.card_Ico]; omega
            exact hcard_f
          rw [h1, one_mul, h2]
  have hcomb : (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k))⁻¹ *
      Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) ≤
      ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i) := by
    have hden_pos : 0 < ((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) := by
      have hMnn : 0 ≤ Mfac := by unfold Mfac; positivity
      rcases Nat.eq_zero_or_pos (m - k) with h0 | hpos
      · rw [h0, pow_zero, mul_one]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
      · have hm_pos : 1 ≤ m := by omega
        have hMp : 0 < Mfac := by unfold Mfac; have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos; positivity
        exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hMp _)
    rw [inv_mul_le_iff₀ hden_pos]
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h35' : Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) ≤
        ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), smithNormZ bd.meas a b n (F i * G) :=
      (inv_mul_le_iff₀ hfac_pos).mp h35
    have hmul := mul_le_mul_of_nonneg_left hprod_F_le hfac_pos.le
    linarith [mul_assoc ((Nat.factorial (m + 1) : ℕ) : ℝ) (Mfac ^ (m - k)) (∏ i : Fin (m + 1), smithNormZ bd.meas a b n (Q i))]
  refine le_trans ?_ hcomb
  have hfac_le' : ((Nat.factorial (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * n) := by
    have haux : ∀ r : ℕ, 1 ≤ r → Nat.factorial (r + 1) ≤ (r + 1) ^ r := by
      intro r; induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro _; rcases Nat.eq_zero_or_pos r with rfl | hr
        · decide
        · rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul_left _ ((ih hr).trans (Nat.pow_le_pow_left (by omega) r))
    have h1 : Nat.factorial (m + 1) ≤ (n + 1) ^ n := (Nat.factorial_le (by omega)).trans (haux n (by omega))
    have h2 : (n + 1) ^ n ≤ (n ^ 2) ^ n := Nat.pow_le_pow_left (by nlinarith) n
    have h3 : (n ^ 2) ^ n = n ^ (2 * n) := by rw [← pow_mul]
    exact_mod_cast (h1.trans (h3 ▸ h2))
  have hMfac_le : Mfac ^ (m - k) ≤ (n : ℝ) ^ ((K_M + 8) * n) := by
    have hM_le_1 : Mfac ≤ Kconst * (n : ℝ) ^ 8 := by
      unfold Mfac Kconst
      have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hkm.trans hmn)
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1km : 1 + 2 * (k : ℝ) * (m : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
      have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2n4 : (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 := by ring
      rw [h2n4]
      have hprod : 4 * (m : ℝ) ^ 2 * Cmk * (16 * (n : ℝ) ^ 4) * (1 + 2 * (k : ℝ) * (m : ℝ)) ≤
          (12 * Cmk * 16) * (n : ℝ) ^ 8 := by
        have ha : (m : ℝ) ^ 2 * (1 + 2 * (k : ℝ) * (m : ℝ)) ≤ 3 * (n : ℝ) ^ 4 := by
          have := mul_le_mul hm2 h1km (by positivity) (by positivity); linarith
        nlinarith [show 0 ≤ Cmk * (n : ℝ) ^ 4 by positivity]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 8 by positivity]
    have hK_le : Kconst ≤ (n : ℝ) ^ K_M :=
      hK_M.le.trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := K_M)).le)
    have hM_le_n : Mfac ≤ (n : ℝ) ^ (K_M + 8) := by
      calc Mfac ≤ Kconst * (n : ℝ) ^ 8 := hM_le_1
        _ ≤ (n : ℝ) ^ K_M * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (n : ℝ) ^ (K_M + 8) := by rw [← pow_add]
    calc Mfac ^ (m - k) ≤ ((n : ℝ) ^ (K_M + 8)) ^ (m - k) := pow_le_pow_left₀ (by unfold Mfac; positivity) hM_le_n _
      _ = (n : ℝ) ^ ((K_M + 8) * (m - k)) := by rw [← pow_mul]
      _ ≤ (n : ℝ) ^ ((K_M + 8) * n) := by
          apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega))
          exact Nat.mul_le_mul_left _ (by omega)
  have hexp_ratio : Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) ≤
      (n : ℝ) ^ (L_I * n) * Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) := by
    have h1 : Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) =
        Real.exp (-((n : ℝ) - (m : ℝ) / 2) * smithEnergy bd.meas) *
          Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hnm_nn : 0 ≤ (n : ℝ) - (m : ℝ) / 2 := by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
    have hnm_le : (n : ℝ) - (m : ℝ) / 2 ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle_exp : Real.exp (-((n : ℝ) - (m : ℝ) / 2) * smithEnergy bd.meas) ≤ (Real.exp |smithEnergy bd.meas|) ^ n := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have habs : -smithEnergy bd.meas ≤ |smithEnergy bd.meas| := neg_le_abs _
      nlinarith [abs_nonneg (smithEnergy bd.meas)]
    have hLI_pow : Real.exp |smithEnergy bd.meas| ≤ (n : ℝ) ^ L_I :=
      hL_I.le.trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := L_I)).le)
    calc Real.exp (-((n : ℝ) - (m : ℝ) / 2) * smithEnergy bd.meas)
        ≤ (Real.exp |smithEnergy bd.meas|) ^ n := hle_exp
      _ ≤ ((n : ℝ) ^ L_I) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hLI_pow n
      _ = (n : ℝ) ^ (L_I * n) := by rw [← pow_mul]
  have hden_pos : 0 < ((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) := by
    rcases Nat.eq_zero_or_pos (m - k) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    · have hm_pos : 1 ≤ m := by omega
      have hMp : 0 < Mfac := by unfold Mfac; have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos; positivity
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hMp _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (Kexp * n) := pow_pos hn_pos _
  have hden_le : ((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) * (n : ℝ) ^ (L_I * n) ≤ (n : ℝ) ^ (Kexp * n) := by
    have hmul1 : ((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) ≤ (n : ℝ) ^ (2 * n) * (n : ℝ) ^ ((K_M + 8) * n) :=
      mul_le_mul hfac_le' hMfac_le (by unfold Mfac; positivity) (by positivity)
    calc ((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) * (n : ℝ) ^ (L_I * n)
        ≤ ((n : ℝ) ^ (2 * n) * (n : ℝ) ^ ((K_M + 8) * n)) * (n : ℝ) ^ (L_I * n) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = (n : ℝ) ^ (2 * n + (K_M + 8) * n + L_I * n) := by rw [← pow_add, ← pow_add]
      _ = (n : ℝ) ^ (Kexp * n) := by congr 1; unfold Kexp; ring
  clear * - hexp_ratio hden_le hden_pos hpow_pos
  have h1 : (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k)) *
      Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) ≤
      (n : ℝ) ^ (Kexp * n) *
      Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) := by
    calc (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k)) *
            Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)
        ≤ (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k)) *
            ((n : ℝ) ^ (L_I * n) * Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas)) :=
          mul_le_mul_of_nonneg_left hexp_ratio hden_pos.le
      _ = (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k) * (n : ℝ) ^ (L_I * n)) *
            Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) := by ring
      _ ≤ (n : ℝ) ^ (Kexp * n) *
            Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) :=
          mul_le_mul_of_nonneg_right hden_le (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hden_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpow_pos.le)
  calc ((n : ℝ) ^ (Kexp * n))⁻¹ * Real.exp ((((m : ℝ) * (n : ℝ) - (m : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)
      ≤ ((n : ℝ) ^ (Kexp * n))⁻¹ * ((((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k))⁻¹ *
          ((n : ℝ) ^ (Kexp * n) * Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas))) := h3
    _ = (((Nat.factorial (m + 1) : ℕ) : ℝ) * Mfac ^ (m - k))⁻¹ *
          Real.exp ((((m + 1 : ℝ) * (n : ℝ) - ((m : ℝ) * (m + 1 : ℝ)) / 2)) * smithEnergy bd.meas) := by
        field_simp [hpow_pos.ne', hden_pos.ne']

private lemma smithNormZ_div_factor {Cmk : ℝ} (hCmk_ge1 : 1 ≤ Cmk)
    (hmark : ∀ (n m : ℕ) (P : ℂ[X]) (α : ℂ), 1 ≤ m → P.natDegree ≤ m → P.eval α = 0 →
      smithNormC bd.meas a b n (P /ₘ (Polynomial.X - Polynomial.C α)) ≤
        Cmk * ((2 * (max n m : ℝ)) ^ 4) * smithNormC bd.meas a b n P)
    (n : ℕ) (hn : 1 ≤ n) (G Q : ℤ[X]) (hG0 : G ≠ 0) (hGQ_deg : (G * Q).natDegree ≤ n) :
    smithNormZ bd.meas a b n Q ≤
      (Cmk * (2 * (n : ℝ)) ^ 4) ^ G.natDegree * smithNormZ bd.meas a b n (G * Q) := by
  unfold smithNormZ
  have hsplit : toC (G * Q) = Polynomial.C (G.leadingCoeff : ℂ) *
      (toC Q * ((toC G).roots.map (fun α => Polynomial.X - Polynomial.C α)).prod) := by
    rw [AuxCommon.toC, Polynomial.map_mul]
    have hfac := (IsAlgClosed.splits (toC G)).eq_prod_roots
    rw [AuxCommon.leadingCoeff_toC] at hfac
    conv_lhs => rw [← AuxCommon.toC, hfac]
    ring
  have hlc_ge1 : (1 : ℝ) ≤ ‖(G.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hG0)
  have hstep : ∀ (s : Multiset ℂ) (P : ℂ[X]),
      P.natDegree + s.card ≤ n →
      smithNormC bd.meas a b n P ≤
        (Cmk * (2 * (n : ℝ)) ^ 4) ^ s.card *
          smithNormC bd.meas a b n (P * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro P _; simp
    | cons α t ih =>
      intro P hdeg
      simp only [Multiset.card_cons] at hdeg
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
      have hdeg2 : (P * (Polynomial.X - Polynomial.C α)).natDegree + t.card ≤ n := by
        have hmul_le : (P * (Polynomial.X - Polynomial.C α)).natDegree ≤ P.natDegree + 1 :=
          (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_sub_C])
        omega
      have h1 : smithNormC bd.meas a b n P ≤
          (Cmk * (2 * (n : ℝ)) ^ 4) * smithNormC bd.meas a b n (P * (Polynomial.X - Polynomial.C α)) := by
        have hm := hmark n n (P * (Polynomial.X - Polynomial.C α)) α hn (by omega) (by simp)
        rw [max_self, mul_comm P, Polynomial.mul_divByMonic_cancel_left P (Polynomial.monic_X_sub_C α),
          mul_comm (Polynomial.X - Polynomial.C α)] at hm
        exact hm
      have h2 := ih (P * (Polynomial.X - Polynomial.C α)) hdeg2
      have h3 : P * ((Polynomial.X - Polynomial.C α) * (t.map (fun β => Polynomial.X - Polynomial.C β)).prod) =
          (P * (Polynomial.X - Polynomial.C α)) * (t.map (fun β => Polynomial.X - Polynomial.C β)).prod := by ring
      rw [h3, pow_succ']
      calc smithNormC bd.meas a b n P
          ≤ (Cmk * (2 * (n : ℝ)) ^ 4) * smithNormC bd.meas a b n (P * (Polynomial.X - Polynomial.C α)) := h1
        _ ≤ (Cmk * (2 * (n : ℝ)) ^ 4) * ((Cmk * (2 * (n : ℝ)) ^ 4) ^ t.card *
              smithNormC bd.meas a b n ((P * (Polynomial.X - Polynomial.C α)) * (t.map (fun β => Polynomial.X - Polynomial.C β)).prod)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Cmk * (2 * (n : ℝ)) ^ 4) * (Cmk * (2 * (n : ℝ)) ^ 4) ^ t.card *
              smithNormC bd.meas a b n ((P * (Polynomial.X - Polynomial.C α)) * (t.map (fun β => Polynomial.X - Polynomial.C β)).prod) := by ring
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hz : smithNormC bd.meas a b n (toC (0 : ℤ[X])) = 0 := by
      unfold smithNormC AuxCommon.toC; simp [bd.hab.le]
    rw [hz]; exact mul_nonneg (by positivity) (bd.smithNormC_nonneg n _)
  · have hdeg_sum : (toC Q).natDegree + (toC G).roots.card ≤ n := by
      rw [AuxCommon.natDegree_toC, AuxCommon.card_roots_toC]
      have hmul_deg : (G * Q).natDegree = G.natDegree + Q.natDegree := Polynomial.natDegree_mul hG0 hQ0
      omega
    have hmain := hstep (toC G).roots (toC Q) hdeg_sum
    rw [AuxCommon.card_roots_toC] at hmain
    have hlc_le : smithNormC bd.meas a b n (toC Q * ((toC G).roots.map (fun α => Polynomial.X - Polynomial.C α)).prod) ≤
        smithNormC bd.meas a b n (toC (G * Q)) := by
      rw [hsplit]
      have hsc := bd.smithNormC_C_mul n (G.leadingCoeff : ℂ) (toC Q * ((toC G).roots.map (fun α => Polynomial.X - Polynomial.C α)).prod)
      rw [hsc]
      have hnn := bd.smithNormC_nonneg n (toC Q * ((toC G).roots.map (fun α => Polynomial.X - Polynomial.C α)).prod)
      nlinarith
    exact hmain.trans (mul_le_mul_of_nonneg_left hlc_le (by positivity))

private lemma smith_thm31_lincomb_norm {a b : ℝ} (bd : BoundedDensityProb a b)
    {n m1 : ℕ} (hn : 2 ≤ n) (hm1 : m1 ≤ n)
    (Q : Fin (n + 1) → ℤ[X])
    (hQ_sort : ∀ i j : Fin (n + 1), i ≤ j → smithNormZ bd.meas a b n (Q i) ≤ smithNormZ bd.meas a b n (Q j))
    (k1 : Fin (n + 1)) (bcoeff : Fin k1.val → ℕ) (hb_le : ∀ i, bcoeff i ≤ 2 * m1)
    (P : ℤ[X]) (hP_eq : P = Q k1 + ∑ i : Fin k1.val, Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩) :
    smithNormZ bd.meas a b n P ≤ 3 * (n : ℝ) ^ 2 * smithNormZ bd.meas a b n (Q k1) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have htri : smithNormZ bd.meas a b n P ≤
      (1 + 2 * (n : ℝ) ^ 2) * smithNormZ bd.meas a b n (Q k1) := by
    rw [hP_eq]
    unfold smithNormZ
    rw [AuxCommon.toC, Polynomial.map_add, Polynomial.map_sum]
    refine (bd.smithNormC_add_le n _ _).trans ?_
    have hsum_le : smithNormC bd.meas a b n (∑ i : Fin k1.val, (Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ)) ≤
        (2 * (n : ℝ) ^ 2) * smithNormC bd.meas a b n (toC (Q k1)) := by
      refine (bd.smithNormC_sum_le Finset.univ n _).trans ?_
      have heach : ∀ i : Fin k1.val,
          smithNormC bd.meas a b n ((Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ)) ≤
          (2 * (n : ℝ)) * smithNormC bd.meas a b n (toC (Q k1)) := by
        intro i
        rw [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, bd.smithNormC_C_mul, Complex.norm_intCast]
        have hb1 : |(bcoeff i : ℝ)| ≤ 2 * (n : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (hb_le i).trans (Nat.mul_le_mul_left 2 hm1)
        have hq1 : smithNormC bd.meas a b n (toC (Q ⟨i.val, by omega⟩)) ≤ smithNormC bd.meas a b n (toC (Q k1)) :=
          hQ_sort ⟨i.val, by omega⟩ k1 (by show i.val ≤ k1.val; exact i.isLt.le)
        exact mul_le_mul hb1 hq1 (bd.smithNormC_nonneg n _) (by positivity)
      calc ∑ i : Fin k1.val, smithNormC bd.meas a b n ((Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩).map (Int.castRingHom ℂ))
          ≤ ∑ _i : Fin k1.val, (2 * (n : ℝ)) * smithNormC bd.meas a b n (toC (Q k1)) :=
            Finset.sum_le_sum fun i _ => heach i
        _ = (k1.val : ℝ) * ((2 * (n : ℝ)) * smithNormC bd.meas a b n (toC (Q k1))) := by
            simp [Finset.sum_const, Fintype.card_fin]
        _ ≤ (n : ℝ) * ((2 * (n : ℝ)) * smithNormC bd.meas a b n (toC (Q k1))) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (bd.smithNormC_nonneg n _))
            exact_mod_cast (show k1.val ≤ n by omega)
        _ = (2 * (n : ℝ) ^ 2) * smithNormC bd.meas a b n (toC (Q k1)) := by ring
    have hnn := bd.smithNormC_nonneg n (toC (Q k1))
    linarith
  have h12 : 1 + 2 * (n : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  exact htri.trans (mul_le_mul_of_nonneg_right h12 (bd.smithNormC_nonneg n _))

private lemma smith_thm31_pad {a b : ℝ} (bd : BoundedDensityProb a b)
    {n m1 s : ℕ} (hn : 2 ≤ n) (hm1 : m1 ≤ n) (hnm1 : n - m1 ≤ s)
    {Qsf : ℤ[X]} (hQsf_ne : Qsf ≠ 0) (hQsf_deg_eq : Qsf.natDegree = m1)
    (hQsf_sf : Squarefree (Qsf.map (Int.castRingHom ℚ))) :
    ∃ R : ℤ[X],
      R.natDegree = n ∧
      Squarefree (R.map (Int.castRingHom ℚ)) ∧
      smithNormZ bd.meas a b n R ≤ (max |a| |b| + (n : ℝ)) ^ s * smithNormZ bd.meas a b n Qsf := by
  classical
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  let badRoots : Finset ℕ := (Finset.range (n + 1)).filter (fun c : ℕ => Qsf.eval (c : ℤ) = 0)
  have hbad_card : badRoots.card ≤ m1 := by
    have hsub : badRoots.image (fun c : ℕ => (c : ℤ)) ⊆ Qsf.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQsf_ne, IsRoot.def]
      exact (Finset.mem_filter.mp hc).2
    have h1 : badRoots.card = (badRoots.image (fun c : ℕ => (c : ℤ))).card :=
      (Finset.card_image_of_injective badRoots Nat.cast_injective).symm
    have h2 : (Qsf.roots.toFinset).card ≤ Qsf.roots.card := Multiset.toFinset_card_le _
    have h3 : Qsf.roots.card ≤ Qsf.natDegree := Polynomial.card_roots' Qsf
    exact (h1.le.trans (Finset.card_le_card hsub)).trans ((h2.trans h3).trans hQsf_deg_eq.le)
  let avail : Finset ℕ := (Finset.range (n + 1)) \ badRoots
  have havail_card : n - m1 ≤ avail.card := by
    have hsub : badRoots ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq havail_card
  let pad : ℤ[X] := ∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℤ))
  let R : ℤ[X] := Qsf * pad
  have hpad_monic : pad.Monic := Polynomial.monic_prod_of_monic S _ fun c _ => Polynomial.monic_X_sub_C (c : ℤ)
  have hpad_deg : pad.natDegree = n - m1 := by
    unfold pad
    rw [Polynomial.natDegree_prod S _ (fun c _ => (Polynomial.monic_X_sub_C (c : ℤ)).ne_zero)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hS_card]
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul hQsf_ne hpad_monic.ne_zero, hQsf_deg_eq, hpad_deg]
    omega
  · rw [Polynomial.map_mul, Polynomial.map_prod]
    have hpad_sf : Squarefree (∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℚ))) := by
      have hsep : (∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℚ))).Separable :=
        Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => Nat.cast_injective h
      exact PerfectField.separable_iff_squarefree.mp hsep
    have hcop : IsCoprime (Qsf.map (Int.castRingHom ℚ)) (∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℚ))) := by
      refine IsCoprime.prod_right fun c hc => ?_
      have hc_avail := hS_sub hc
      have hc_in : c ∈ Finset.range (n + 1) := (Finset.mem_sdiff.mp hc_avail).1
      have hc_not : c ∉ badRoots := (Finset.mem_sdiff.mp hc_avail).2
      have hne0 : Qsf.eval (c : ℤ) ≠ 0 := fun h0 => hc_not (Finset.mem_filter.mpr ⟨hc_in, h0⟩)
      have hneQ : (Qsf.map (Int.castRingHom ℚ)).eval (c : ℚ) ≠ 0 := by
        have : (Qsf.map (Int.castRingHom ℚ)).eval (c : ℚ) = ((Qsf.eval (c : ℤ) : ℤ) : ℚ) := by
          rw [show (c : ℚ) = (Int.castRingHom ℚ) (c : ℤ) from by simp, Polynomial.eval_map_apply]; rfl
        rw [this]; exact Int.cast_ne_zero.mpr hne0
      exact (Polynomial.irreducible_X_sub_C (c : ℚ)).coprime_iff_not_dvd.mpr
        (fun hdvd => hneQ (Polynomial.dvd_iff_isRoot.mp hdvd)) |>.symm
    have hmap_pad : ∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℤ)).map (Int.castRingHom ℚ) =
        ∏ c ∈ S, (Polynomial.X - Polynomial.C (c : ℚ)) :=
      Finset.prod_congr rfl fun c _ => by simp
    rw [hmap_pad]
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hQsf_sf, hpad_sf⟩
  · unfold smithNormZ
    have hpad_bd : ∀ x ∈ Icc a b, ‖(toC pad).eval (x : ℂ)‖ ≤ (max |a| |b| + (n : ℝ)) ^ (n - m1) := by
      intro x hx
      unfold pad AuxCommon.toC
      rw [Polynomial.map_prod, Polynomial.eval_prod, norm_prod]
      rw [← hS_card, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) fun c hc => ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Int.coe_castRingHom, Int.cast_natCast]
      have hx_le : |x| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
               by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
      have hc_le : (c : ℝ) ≤ (n : ℝ) := by
        have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hS_sub hc)).1
        exact_mod_cast (show c ≤ n by omega)
      have h1 : ‖(x : ℂ) - (c : ℂ)‖ = |x - (c : ℝ)| := by
        rw [show (c : ℂ) = ((c : ℝ) : ℂ) from by norm_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      calc |x - (c : ℝ)| ≤ |x| + |(c : ℝ)| := abs_sub _ _
        _ = |x| + (c : ℝ) := by rw [show |(c : ℝ)| = (c : ℝ) from abs_of_nonneg (Nat.cast_nonneg c)]
        _ ≤ max |a| |b| + (n : ℝ) := by linarith
    have hmul_le : smithNormC bd.meas a b n (toC R) ≤
        (max |a| |b| + (n : ℝ)) ^ (n - m1) * smithNormC bd.meas a b n (toC Qsf) := by
      unfold smithNormC
      refine Real.sSup_le ?_ (mul_nonneg (by positivity) (bd.smithNormC_nonneg n _))
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hev : (toC R).eval (x : ℂ) = (toC Qsf).eval (x : ℂ) * (toC pad).eval (x : ℂ) := by
        unfold R AuxCommon.toC; rw [Polynomial.map_mul, Polynomial.eval_mul]
      rw [hev, norm_mul]
      calc (smithWeight bd.meas x) ^ n * (‖(toC Qsf).eval (x : ℂ)‖ * ‖(toC pad).eval (x : ℂ)‖)
          = ‖(toC pad).eval (x : ℂ)‖ * ((smithWeight bd.meas x) ^ n * ‖(toC Qsf).eval (x : ℂ)‖) := by ring
        _ ≤ (max |a| |b| + (n : ℝ)) ^ (n - m1) * smithNormC bd.meas a b n (toC Qsf) :=
            mul_le_mul (hpad_bd x hx) (bd.le_smithNormC n (toC Qsf) hx)
              (mul_nonneg (pow_nonneg (bd.smithWeight_pos x).le n) (norm_nonneg _)) (by positivity)
    have hpow_le : (max |a| |b| + (n : ℝ)) ^ (n - m1) ≤ (max |a| |b| + (n : ℝ)) ^ s :=
      pow_le_pow_right₀ (by have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _); linarith) hnm1
    exact hmul_le.trans (mul_le_mul_of_nonneg_right hpow_le (bd.smithNormC_nonneg n _))

theorem smith_thm31
    (harith : ∀ P : ℤ[X], P ≠ 0 → 0 ≤ ∫ x, Real.log |evalR P x| ∂bd.meas) :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∃ R : ℤ[X],
        R.natDegree = n ∧
        Squarefree (R.map (Int.castRingHom ℚ)) ∧
        smithNormZ bd.meas a b n R ≤ (n : ℝ) ^ (C * (Nat.sqrt n + 1)) := by
  classical
  have hI_nonpos : smithEnergy bd.meas ≤ 0 := bd.smith_cor37 harith
  obtain ⟨C36, h36⟩ := bd.smith_prop36
  obtain ⟨C38, h38⟩ := bd.smith_lemma38
  obtain ⟨Cmk, hCmk_ge1, hmark⟩ := bd.markov_div_root
  obtain ⟨K_mk, hK_mk⟩ := exists_nat_gt (Cmk * 16)
  obtain ⟨K_ab, hK_ab⟩ := exists_nat_gt (max |a| |b| + 1)
  let C : ℕ := 4 * (C36 + C38) + (K_mk + 4) + (K_ab + 1) + 4
  refine ⟨C, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  let s : ℕ := Nat.sqrt n
  have hs_pos : 1 ≤ s := by
    have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact this
  have hn_le_4s2 : n ≤ 4 * s * s := by
    have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have : (s + 1) * (s + 1) ≤ 4 * s * s := by nlinarith
    omega
  obtain ⟨Q0, hQ0_deg, hQ0_li, hQ0_prod⟩ := h36 n hn
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort (fun i : Fin (n + 1) => smithNormZ bd.meas a b n (Q0 i))
  let Q : Fin (n + 1) → ℤ[X] := fun i => Q0 (σ i)
  have hQ_deg : ∀ i, (Q i).natDegree ≤ n := fun i => hQ0_deg (σ i)
  have hQ_li : LinearIndependent ℚ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℚ)) :=
    hQ0_li.comp σ σ.injective
  have hQ_ne : ∀ i, Q i ≠ 0 := fun i h0 => by
    have := hQ_li.ne_zero i
    rw [h0, Polynomial.map_zero] at this; exact this rfl
  have hQ_sort : ∀ i j : Fin (n + 1), i ≤ j → smithNormZ bd.meas a b n (Q i) ≤ smithNormZ bd.meas a b n (Q j) :=
    Tuple.monotone_sort (fun i : Fin (n + 1) => smithNormZ bd.meas a b n (Q0 i))
  have hQ_prod : (∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i)) ≤
      (n : ℝ) ^ (C36 * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
    have hperm : ∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i) =
        ∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q0 i) :=
      Equiv.prod_comp σ (fun i => smithNormZ bd.meas a b n (Q0 i))
    rw [hperm]; exact hQ0_prod
  have hgcd_each : ∀ k : Fin (n + 1),
      ∃ (G : ℤ[X]) (P : Fin (k.val + 1) → ℤ[X]),
        G ≠ 0 ∧ G.IsPrimitive ∧ (∀ i, P i ≠ 0) ∧
        (∀ i : Fin (k.val + 1), Q ⟨i.val, by omega⟩ = G * P i) ∧
        (∀ d : ℚ[X], (∀ i, d ∣ (P i).map (Int.castRingHom ℚ)) → IsUnit d) := fun k =>
    exists_primGcd_fin (fun i : Fin (k.val + 1) => Q ⟨i.val, by omega⟩) (fun i => hQ_ne _)
  choose Gk Pk hGk0 hGk_prim hPk_ne hGk_eq hPk_cop using hgcd_each
  let mk : Fin (n + 1) → ℕ := fun k => Finset.univ.sup (fun i : Fin (k.val + 1) => (Pk k i).natDegree)
  have hmk_le : ∀ k : Fin (n + 1), mk k ≤ n := by
    intro k
    rw [Finset.sup_le_iff]
    intro i _
    have hmul := congrArg Polynomial.natDegree (hGk_eq k i)
    rw [Polynomial.natDegree_mul (hGk0 k) (hPk_ne k i)] at hmul
    have hle := hQ_deg ⟨i.val, by omega⟩
    omega
  have hmk_ge : ∀ k : Fin (n + 1), k.val ≤ mk k := by
    intro k
    have hPk_li : LinearIndependent ℚ (fun i : Fin (k.val + 1) => (Pk k i).map (Int.castRingHom ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hG_mul : (Gk k).map (Int.castRingHom ℚ) * ∑ i : Fin (k.val + 1), c i • (Pk k i).map (Int.castRingHom ℚ) = 0 := by
        rw [hc, mul_zero]
      have hQ0' : ∑ i : Fin (n + 1),
          (if h : i.val < k.val + 1 then c ⟨i.val, h⟩ else 0) • (Q i).map (Int.castRingHom ℚ) = 0 := by
        rw [Finset.mul_sum] at hG_mul
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val < k.val + 1)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ i.val < k.val + 1),
            (if h : i.val < k.val + 1 then c ⟨i.val, h⟩ else 0) • (Q i).map (Int.castRingHom ℚ) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp only [(Finset.mem_filter.mp hi).2, dite_false, zero_smul]
        rw [hzero, add_zero, ← hG_mul]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.is_lt⟩, Fin.ext rfl⟩
        · intro i hi
          have hlt : i.val < k.val + 1 := (Finset.mem_filter.mp hi).2
          simp only [hlt, dite_true]
          rw [hGk_eq k ⟨i.val, hlt⟩, Polynomial.map_mul, mul_smul_comm]
      intro i
      have hi := Fintype.linearIndependent_iff.mp hQ_li _ hQ0' ⟨i.val, by omega⟩
      simpa [i.is_lt] using hi
    let Vm : Submodule ℚ ℚ[X] := Polynomial.degreeLT ℚ (mk k + 1)
    let PV : Fin (k.val + 1) → Vm := fun i => ⟨(Pk k i).map (Int.castRingHom ℚ), by
      rw [Polynomial.mem_degreeLT]
      have hle : (Pk k i).natDegree ≤ mk k := Finset.le_sup (f := fun i : Fin (k.val + 1) => (Pk k i).natDegree) (Finset.mem_univ i)
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
        (Polynomial.natDegree_map_le.trans hle))).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))⟩
    have hPV_li : LinearIndependent ℚ PV := hPk_li.of_comp Vm.subtype
    have hcard := hPV_li.fintype_card_le_finrank
    rw [Fintype.card_fin, (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℚ (mk k + 1))).trans (Fintype.card_fin (mk k + 1))] at hcard
    omega
  have hmk0 : mk ⟨0, by omega⟩ = 0 := by
    have hu : IsUnit ((Pk ⟨0, by omega⟩ 0).map (Int.castRingHom ℚ)) :=
      hPk_cop ⟨0, by omega⟩ _ (fun i => by
        have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero] at this ⊢; omega)
        subst hi; exact dvd_rfl)
    have hdeg0 : ((Pk ⟨0, by omega⟩ 0).map (Int.castRingHom ℚ)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at hdeg0
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro i _
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero] at this ⊢; omega)
    subst hi; omega
  let goodK : Finset (Fin (n + 1)) := Finset.univ.filter (fun k : Fin (n + 1) => s ≤ n - mk k)
  have hgood_ne : goodK.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk0]; have := Nat.sqrt_le_self n; omega⟩⟩
  let k0 : Fin (n + 1) := goodK.max' hgood_ne
  have hk0_good : s ≤ n - mk k0 := (Finset.mem_filter.mp (Finset.max'_mem goodK hgood_ne)).2
  let m0 : ℕ := mk k0
  have hm0_lt_n : m0 < n := by omega
  have hm0_ge_k0 : k0.val ≤ m0 := hmk_ge k0
  have hQ_m01_bound : smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩) ≤ (n : ℝ) ^ (4 * (C36 + C38) * s) := by
    have hQsub_li : LinearIndependent ℚ (fun i : Fin (m0 + 1) => (Q ⟨i.val, by omega⟩).map (Int.castRingHom ℚ)) :=
      hQ_li.comp (fun i : Fin (m0 + 1) => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
    have h38_lo := h38 k0.val m0 n (fun i => Q ⟨i.val, by omega⟩) (Gk k0) (Pk k0)
      hm0_ge_k0 hm0_lt_n.le hn (fun i => hQ_deg _) hQsub_li
      (fun i j hij => hQ_sort _ _ hij) (hGk0 k0) (hGk_prim k0) (harith (Gk k0) (hGk0 k0))
      (fun i => hGk_eq k0 i) (hPk_ne k0) (hPk_cop k0) rfl
    have hsplit_prod : (∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i)) =
        (∏ i : Fin (m0 + 1), smithNormZ bd.meas a b n (Q ⟨i.val, by omega⟩)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => m0 < i.val), smithNormZ bd.meas a b n (Q i)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n + 1) => i.val < m0 + 1)]
      congr 1
      · refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.is_lt⟩, Fin.ext rfl⟩
        · intro _ _; rfl
      · refine Finset.prod_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) (fun _ _ => rfl)
    have htail_card : (Finset.univ.filter (fun i : Fin (n + 1) => m0 < i.val)).card = n - m0 := by
      have hbij : (Finset.univ.filter (fun i : Fin (n + 1) => m0 < i.val)).card = (Finset.Ico (m0 + 1) (n + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hi).2; omega, i.is_lt⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := (Finset.mem_Ico.mp hr).1; omega⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have htail_ge : (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => m0 < i.val), smithNormZ bd.meas a b n (Q i) := by
      rw [← htail_card, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => show 0 ≤ smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩) from bd.smithNormC_nonneg n _) fun i hi =>
        hQ_sort ⟨m0 + 1, by omega⟩ i (by show m0 + 1 ≤ i.val; have := (Finset.mem_filter.mp hi).2; omega)
    have hlo_pos : 0 < ((n : ℝ) ^ (C38 * n))⁻¹ * Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) := by
      positivity
    have hprod_le : (((n : ℝ) ^ (C38 * n))⁻¹ * Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)) *
        (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) ≤
        (n : ℝ) ^ (C36 * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
      calc (((n : ℝ) ^ (C38 * n))⁻¹ * Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)) *
              (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0)
          ≤ (∏ i : Fin (m0 + 1), smithNormZ bd.meas a b n (Q ⟨i.val, by omega⟩)) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => m0 < i.val), smithNormZ bd.meas a b n (Q i)) :=
            mul_le_mul h38_lo htail_ge (pow_nonneg (bd.smithNormC_nonneg n _) _)
              (Finset.prod_nonneg fun _ _ => bd.smithNormC_nonneg n _)
        _ = ∏ i : Fin (n + 1), smithNormZ bd.meas a b n (Q i) := hsplit_prod.symm
        _ ≤ (n : ℝ) ^ (C36 * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := hQ_prod
    have hpow_le : (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) ≤ (n : ℝ) ^ ((C36 + C38) * n) := by
      have hexp_le : Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) ≤
          Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) := by
        apply Real.exp_le_exp.mpr
        have hdiff : ((n : ℝ) ^ 2 / 2) - ((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2) = ((n : ℝ) - (m0 : ℝ)) ^ 2 / 2 := by ring
        nlinarith [sq_nonneg ((n : ℝ) - (m0 : ℝ))]
      have hmul_back : (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) *
          Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) ≤
          (n : ℝ) ^ ((C36 + C38) * n) *
          Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hn_pos.le (C38 * n))
        have hsimpL : (n : ℝ) ^ (C38 * n) * ((((n : ℝ) ^ (C38 * n))⁻¹ *
            Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas)) *
            (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0)) =
            (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) *
            Real.exp ((((m0 : ℝ) * (n : ℝ) - (m0 : ℝ) ^ 2 / 2)) * smithEnergy bd.meas) := by
          field_simp [pow_ne_zero _ hn_pos.ne']
        have hsimpR : (n : ℝ) ^ (C38 * n) * ((n : ℝ) ^ (C36 * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas)) =
            (n : ℝ) ^ ((C36 + C38) * n) * Real.exp (((n : ℝ) ^ 2 / 2) * smithEnergy bd.meas) := by
          rw [← mul_assoc, ← pow_add, show C38 * n + C36 * n = (C36 + C38) * n by ring]
        rw [hsimpL, hsimpR] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      exact le_of_mul_le_mul_right hmul_back (Real.exp_pos _)
    have hpow_le2 : (smithNormZ bd.meas a b n (Q ⟨m0 + 1, by omega⟩)) ^ (n - m0) ≤
        ((n : ℝ) ^ (4 * (C36 + C38) * s)) ^ (n - m0) := by
      rw [← pow_mul]
      refine hpow_le.trans (pow_le_pow_right₀ (by linarith) ?_)
      have : n ≤ 4 * s * (n - m0) := hn_le_4s2.trans (Nat.mul_le_mul_left _ hk0_good)
      have : (C36 + C38) * n ≤ (C36 + C38) * (4 * s * (n - m0)) := Nat.mul_le_mul_left _ this
      linarith
    exact le_of_pow_le_pow_left₀ (by omega : n - m0 ≠ 0) (by positivity) hpow_le2
  let k1 : Fin (n + 1) := ⟨m0 + 1, by omega⟩
  have hk1_gt : k0 < k1 := by show k0.val < m0 + 1; omega
  have hnm1_lt_s : n - mk k1 < s := by
    by_contra hge
    push Not at hge
    have hmem : k1 ∈ goodK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    exact absurd (Finset.le_max' goodK k1 hmem) (not_le.mpr hk1_gt)
  let m1 : ℕ := mk k1
  obtain ⟨bcoeff, hb_le, hQsf_deg, hQsf_sf⟩ := exists_squarefree_lincomb (Pk k1) (hPk_ne k1) (hPk_cop k1)
  have hQsf_deg_eq : (Pk k1 (Fin.last k1.val) + ∑ i : Fin k1.val, Polynomial.C (bcoeff i : ℤ) * Pk k1 i.castSucc).natDegree = m1 :=
    hQsf_deg
  let Qsf : ℤ[X] := Pk k1 (Fin.last k1.val) + ∑ i : Fin k1.val, Polynomial.C (bcoeff i : ℤ) * Pk k1 i.castSucc
  have hQsf_ne : Qsf ≠ 0 := by
    intro h0; change Squarefree (Qsf.map (Int.castRingHom ℚ)) at hQsf_sf
    rw [h0, Polynomial.map_zero] at hQsf_sf; exact not_squarefree_zero hQsf_sf
  have hQsf_G_eq : Gk k1 * Qsf = Q k1 + ∑ i : Fin k1.val, Polynomial.C (bcoeff i : ℤ) * Q ⟨i.val, by omega⟩ := by
    unfold Qsf
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact (hGk_eq k1 (Fin.last k1.val)).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← hGk_eq k1 i.castSucc]; rfl
  have hQsf_G_deg : (Gk k1 * Qsf).natDegree ≤ n := by
    rw [hQsf_G_eq]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (hQ_deg k1) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (hQ_deg _)⟩
  have hG1_deg : (Gk k1).natDegree ≤ s := by
    have hmul := Polynomial.natDegree_mul (hGk0 k1) hQsf_ne
    have : (Gk k1).natDegree + m1 ≤ n := by rw [← hQsf_deg_eq, ← hmul]; exact hQsf_G_deg
    omega
  have hQsf_G_norm : smithNormZ bd.meas a b n (Gk k1 * Qsf) ≤ 3 * (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * (C36 + C38) * s) :=
    (bd.smith_thm31_lincomb_norm hn (hmk_le k1) Q hQ_sort k1 bcoeff hb_le (Gk k1 * Qsf) hQsf_G_eq).trans
      (mul_le_mul_of_nonneg_left hQ_m01_bound (by positivity))
  have hQsf_norm : smithNormZ bd.meas a b n Qsf ≤
      (Cmk * (2 * (n : ℝ)) ^ 4) ^ s * (3 * (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * (C36 + C38) * s)) := by
    have hdiv := bd.smithNormZ_div_factor hCmk_ge1 hmark n (by omega) (Gk k1) Qsf (hGk0 k1) hQsf_G_deg
    have h1_le : (1 : ℝ) ≤ Cmk * (2 * (n : ℝ)) ^ 4 :=
      one_le_mul_of_one_le_of_one_le hCmk_ge1 (one_le_pow₀ (by linarith [hn_ge2]))
    have hpow_mono : (Cmk * (2 * (n : ℝ)) ^ 4) ^ (Gk k1).natDegree ≤ (Cmk * (2 * (n : ℝ)) ^ 4) ^ s :=
      pow_le_pow_right₀ h1_le hG1_deg
    exact hdiv.trans (mul_le_mul hpow_mono hQsf_G_norm (bd.smithNormC_nonneg n _) (by positivity))
  obtain ⟨R, hR_deg, hR_sf, hR_le⟩ :=
    bd.smith_thm31_pad hn (hmk_le k1) hnm1_lt_s.le hQsf_ne hQsf_deg_eq hQsf_sf
  refine ⟨R, hR_deg, hR_sf, ?_⟩
  ·
    have h1 : max |a| |b| + (n : ℝ) ≤ (n : ℝ) ^ (K_ab + 1) := by
      have hkab : max |a| |b| + 1 ≤ (n : ℝ) ^ K_ab :=
        hK_ab.le.trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := K_ab)).le)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ K_ab := one_le_pow₀ (by linarith)
      calc max |a| |b| + (n : ℝ) ≤ (max |a| |b| + 1) * (n : ℝ) := by
            have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
            have hle1 : max |a| |b| ≤ max |a| |b| * (n : ℝ) := le_mul_of_one_le_right hmax_nn (by linarith [hn_ge2])
            linarith
        _ ≤ (n : ℝ) ^ K_ab * (n : ℝ) := mul_le_mul_of_nonneg_right hkab hn_pos.le
        _ = (n : ℝ) ^ (K_ab + 1) := by rw [pow_succ]
    have h2 : Cmk * (2 * (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (K_mk + 4) := by
      have hkmk : Cmk * 16 ≤ (n : ℝ) ^ K_mk :=
        hK_mk.le.trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := K_mk)).le)
      calc Cmk * (2 * (n : ℝ)) ^ 4 = (Cmk * 16) * (n : ℝ) ^ 4 := by ring
        _ ≤ (n : ℝ) ^ K_mk * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hkmk (by positivity)
        _ = (n : ℝ) ^ (K_mk + 4) := by rw [← pow_add]
    have h3 : 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := mul_le_mul hn_ge2 hn_ge2 (by norm_num) (by linarith [hn_ge2])
        linarith
      have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg (n : ℝ))
      have hsq2 : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 := by ring
      linarith
    calc smithNormZ bd.meas a b n R
        ≤ (max |a| |b| + (n : ℝ)) ^ s * ((Cmk * (2 * (n : ℝ)) ^ 4) ^ s * (3 * (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * (C36 + C38) * s))) :=
          hR_le.trans (mul_le_mul_of_nonneg_left hQsf_norm (by positivity))
      _ ≤ ((n : ℝ) ^ (K_ab + 1)) ^ s * (((n : ℝ) ^ (K_mk + 4)) ^ s * ((n : ℝ) ^ 4 * (n : ℝ) ^ (4 * (C36 + C38) * s))) := by
          refine mul_le_mul (pow_le_pow_left₀ (by have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _); positivity) h1 s)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 s) (mul_le_mul_of_nonneg_right h3 (by positivity))
              (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((K_ab + 1) * s + (K_mk + 4) * s + 4 + 4 * (C36 + C38) * s) := by
          simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (n : ℝ) ^ (C * (s + 1)) := by
          apply pow_le_pow_right₀ (by linarith [hn_ge2])
          unfold C
          let A : ℕ := 4 * (C36 + C38) + (K_mk + 4) + (K_ab + 1)
          have hA : (K_ab + 1) * s + (K_mk + 4) * s + 4 + 4 * (C36 + C38) * s = A * s + 4 := by
            unfold A; ring
          have hle : A * s + 4 ≤ (A + 4) * (s + 1) := by
            calc A * s + 4 ≤ A * s + 4 + (4 * s + A) := Nat.le_add_right _ _
              _ = (A + 4) * (s + 1) := by ring
          exact hA.le.trans hle

end BoundedDensityProb

end Trace86

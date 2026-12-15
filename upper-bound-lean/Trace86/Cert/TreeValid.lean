module

public import Trace86.FmmTreeWalkFastSound
public import Trace86.Cert.DataCheck
public import Trace86.Cert.TreeCheck00
public import Trace86.Cert.TreeCheck01
public import Trace86.Cert.TreeCheck02
public import Trace86.Cert.TreeCheck03
public import Trace86.Cert.TreeCheck04
public import Trace86.Cert.TreeCheck05
public import Trace86.Cert.TreeCheck06
public import Trace86.Cert.TreeCheck07

@[expose] public section

open MeasureTheory Set Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

theorem checkTreeRange_extract : ∀ (n i0 : ℕ), checkTreeRange n i0 = true →
    ∀ i, i0 ≤ i → i < i0 + n →
      (getTree i).1.2.2.1.natAbs ≤ 8 * S ∧
      checkInternalNodeFast getKnot (getTree i).1 (getTree (getTree i).2.1).1 (getTree (getTree i).2.2).1 = true := by
  intro n
  induction n with
  | zero => intro i0 _ i h1 h2; omega
  | succ n ih =>
    intro i0 hchk i h1 h2
    unfold checkTreeRange at hchk
    dsimp only at hchk
    cases hok : (Nat.ble (getTree i0).1.2.2.1.natAbs (Nat.mul 8 S) &&
        checkInternalNodeFast getKnot (getTree i0).1 (getTree (getTree i0).2.1).1 (getTree (getTree i0).2.2).1) with
    | false => rw [hok] at hchk; simp at hchk
    | true =>
      rw [hok] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true] at hok
      by_cases hi : i = i0
      · subst hi; exact ⟨Nat.ble_eq.mp hok.1, hok.2⟩
      · exact ih (Nat.add i0 1) hchk i (by change i0 + 1 ≤ i; omega) (by change i < i0 + 1 + n; omega)

theorem internalNode_checked (i : ℕ) (hi : i < N_INT) :
    (getTree i).1.2.2.1.natAbs ≤ 8 * S ∧
    checkInternalNodeFast getKnot (getTree i).1 (getTree (getTree i).2.1).1 (getTree (getTree i).2.2).1 = true := by
  have hN : N_INT = 3556 := rfl
  by_cases h0 : i < 445
  · exact checkTreeRange_extract 445 0 treeCheck00_ok i (Nat.zero_le _) h0
  · by_cases h1 : i < 890
    · exact checkTreeRange_extract 445 445 treeCheck01_ok i (by omega) (by omega)
    · by_cases h2 : i < 1335
      · exact checkTreeRange_extract 445 890 treeCheck02_ok i (by omega) (by omega)
      · by_cases h3 : i < 1780
        · exact checkTreeRange_extract 445 1335 treeCheck03_ok i (by omega) (by omega)
        · by_cases h4 : i < 2225
          · exact checkTreeRange_extract 445 1780 treeCheck04_ok i (by omega) (by omega)
          · by_cases h5 : i < 2670
            · exact checkTreeRange_extract 445 2225 treeCheck05_ok i (by omega) (by omega)
            · by_cases h6 : i < 3115
              · exact checkTreeRange_extract 445 2670 treeCheck06_ok i (by omega) (by omega)
              · exact checkTreeRange_extract 441 3115 treeCheck07_ok i (by omega) (by omega)

private theorem list_headD_eq_getD_zero {α : Type*} (xs : List α) (d : α) :
    xs.headD d = xs.getD 0 d := by
  cases xs <;> rfl

private theorem shift_d_mul_eq : SHIFT_D_MUL = 2 * 37778931862957161709568 := by
  unfold SHIFT_D_MUL; norm_num

private theorem getKnot_sub_even (k : ℕ) : (getKnot (k + 1) - getKnot k) % 2 = 0 := by
  unfold getKnot
  rw [shift_d_mul_eq]
  generalize (getDataRec (k + 1)).1 = n1
  generalize (getDataRec k).1 = n0
  change (Int.ofNat n1 * (2 * 37778931862957161709568) - Int.ofNat n0 * (2 * 37778931862957161709568)) % 2 = 0
  omega

private theorem computeLeafMoments_fst (a b : Int) (u v : Iv) :
    (computeLeafMoments a b u v).1 = a + (b - a) / 2 := rfl

private theorem computeLeafMoments_snd_fst (a b : Int) (u v : Iv) :
    (computeLeafMoments a b u v).2.1 = (b - a) / 2 := rfl

private theorem computeLeafMoments_snd_snd (a b : Int) (u v : Iv) :
    (computeLeafMoments a b u v).2.2 =
      leafMomentsGo (ivMul ((b - a) / 2, (b - a) / 2) (ivAdd u v))
                    (ivMul ((b - a) / 2, (b - a) / 2) (ivSub v u)) (P_ORD + 1) 0 := rfl

private theorem ivDivNat_eq_scalePos (x : Iv) (d : Nat) : ivDivNat x d = ivScalePos x 1 d := by
  unfold ivDivNat ivScalePos
  rw [show Int.mul x.1 (Int.ofNat 1) = x.1 from Int.mul_one x.1,
      show Int.mul x.2 (Int.ofNat 1) = x.2 from Int.mul_one x.2]

private theorem ivScalePos_one (x : Iv) : ivScalePos x 1 1 = x := by
  rcases x with ⟨a, b⟩
  unfold ivScalePos fdiv cdiv
  have hd1 : ∀ n : ℕ, Nat.div n 1 = n := Nat.div_one
  rw [show Int.mul a (Int.ofNat 1) = a from Int.mul_one a,
      show Int.mul b (Int.ofNat 1) = b from Int.mul_one b]
  refine Prod.ext ?_ ?_
  · cases a with | ofNat m => simp [hd1] | negSucc m => simp [hd1]
  · cases b with | ofNat m => simp [hd1] | negSucc m => cases m <;> simp [Int.negOfNat, hd1]

private theorem leafMoments15Fast_eq (gsum gdif : Iv) :
    leafMoments15Fast gsum gdif = leafMomentsGo gsum gdif (P_ORD + 1) 0 := by
  dsimp [leafMoments15Fast, P_ORD, leafMomentsGo]
  simp only [ivDivNat_eq_scalePos, ivScalePos_one]

private theorem ivMulNatPos_eq (hN : Nat) (x : Iv) :
    ivMulNatPos hN x = ivMul (Int.ofNat hN, Int.ofNat hN) x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem computeLeafMomentsFast_eq (a b : Int) (u v : Iv) :
    computeLeafMomentsFast a b u v = computeLeafMoments a b u v := by
  unfold computeLeafMomentsFast computeLeafMoments
  dsimp only
  cases hh : (b - a) / 2 with
  | ofNat hN =>
    dsimp only
    rw [ivMulNatPos_eq, ivMulNatPos_eq, leafMoments15Fast_eq]; rfl
  | negSucc _ =>
    dsimp only
    rw [leafMoments15Fast_eq]; rfl

private theorem leafNode_valid_gen {k : ℕ} (hk : k < N_SEGS)
    (a b : Int) (u v : Iv)
    (he_a : eCert k = (a : ℝ) / S) (he_b : eCert (k + 1) = (b : ℝ) / S)
    (hka : 0 ≤ a ∧ a ≤ 8 * SI) (hkb : 0 ≤ b ∧ b ≤ 8 * SI)
    (heven : (b - a) % 2 = 0)
    (hu : InIv (GCert k) u) (hv : InIv (GCert (k + 1)) v) :
    NodeValid N_SEGS eCert GCert (makeLeafNodeFast k a b u v) ∧
    (makeLeafNodeFast k a b u v).2.2.1.natAbs ≤ 8 * S := by
  unfold makeLeafNodeFast
  rw [computeLeafMomentsFast_eq]
  set c := computeLeafMoments a b u v
  set wHi := (c.2.2.headD ivZero).2
  set nd : NodeData := (k, Nat.add k 1, c.1, c.2.1, wHi, c.2.2)
  have hD := certDataValid
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  have ha_lt_b : a < b := by
    have hek : eCert k < eCert (k + 1) := he k hk
    rw [he_a, he_b] at hek
    have : (a : ℝ) < (b : ℝ) := (div_lt_div_iff_of_pos_right Sr_pos).mp hek
    exact_mod_cast this
  have h2h : 2 * ((b - a) / 2) = b - a := by omega
  have hc1_eq : c.1 = a + (b - a) / 2 := computeLeafMoments_fst a b u v
  have hc21_eq : c.2.1 = (b - a) / 2 := computeLeafMoments_snd_fst a b u v
  have hc22_eq : c.2.2 =
      leafMomentsGo (ivMul ((b - a) / 2, (b - a) / 2) (ivAdd u v))
                    (ivMul ((b - a) / 2, (b - a) / 2) (ivSub v u)) (P_ORD + 1) 0 :=
    computeLeafMoments_snd_snd a b u v
  have hhPos : 0 < c.2.1 := by rw [hc21_eq]; omega
  have hm_eq : (c.1 : ℝ) / (S : ℝ) = (eCert k + eCert (k + 1)) / 2 := by
    rw [he_a, he_b, hc1_eq]
    have h2hR : (2 : ℝ) * (((b - a) / 2 : Int) : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast h2h
    push_cast; field_simp [Sr_pos.ne']; linarith
  have hh_eq : (c.2.1 : ℝ) / (S : ℝ) = (eCert (k + 1) - eCert k) / 2 := by
    rw [he_a, he_b, hc21_eq]
    have h2hR : (2 : ℝ) * (((b - a) / 2 : Int) : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast h2h
    field_simp [Sr_pos.ne']; linarith
  have hpt : InIv ((eCert (k + 1) - eCert k) / 2) ((b - a) / 2, (b - a) / 2) := by
    rw [← hh_eq]; exact InIv_pt _
  have hgsum : InIv (((eCert (k + 1) - eCert k) / 2) * (GCert k + GCert (k + 1)))
      (ivMul ((b - a) / 2, (b - a) / 2) (ivAdd u v)) :=
    InIv_mul hpt (InIv_add hu hv)
  have hgdif : InIv (((eCert (k + 1) - eCert k) / 2) * (GCert (k + 1) - GCert k))
      (ivMul ((b - a) / 2, (b - a) / 2) (ivSub v u)) :=
    InIv_mul hpt (InIv_sub hv hu)
  obtain ⟨hlm_len0, hlm_get⟩ := leafMomentsGo_spec hgsum hgdif (P_ORD + 1) 0
  have hlm_len : c.2.2.length = P_ORD + 1 := by rw [hc22_eq]; exact hlm_len0
  have hMvalid : ∀ r ≤ P_ORD, InIv (blockNormMoment eCert GCert k (k + 1) ((c.1 : ℝ) / S) ((c.2.1 : ℝ) / S) r)
      (c.2.2.getD r ivZero) := by
    intro r hr
    have h2 := hlm_get r (by omega)
    simp only [Nat.zero_add] at h2
    have hmom : blockNormMoment eCert GCert k (k + 1) ((c.1 : ℝ) / S) ((c.2.1 : ℝ) / S) r =
        if r % 2 = 0 then ((eCert (k + 1) - eCert k) / 2) * (GCert k + GCert (k + 1)) / ((r + 1 : ℕ) : ℝ)
        else ((eCert (k + 1) - eCert k) / 2) * (GCert (k + 1) - GCert k) / ((r + 2 : ℕ) : ℝ) := by
      unfold blockNormMoment
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hm_eq, hh_eq]
      exact integral_norm_pow_mul_pwPiece (he k hk) r
    rw [hmom, hc22_eq]; exact h2
  have hmass_eq : ∑ j ∈ Finset.Ico k (k + 1), ∫ x, pwPiece eCert GCert j x =
      blockNormMoment eCert GCert k (k + 1) ((c.1 : ℝ) / S) ((c.2.1 : ℝ) / S) 0 := by
    unfold blockNormMoment; simp
  have hmass0 : 0 ≤ ∑ j ∈ Finset.Ico k (k + 1), ∫ x, pwPiece eCert GCert j x := by
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    exact integral_nonneg fun x => pwPiece_nonneg (hG k hk.le) (hG (k + 1) hk) x
  have hm0 := hMvalid 0 (Nat.zero_le _)
  have hhead_eq : c.2.2.headD ivZero = c.2.2.getD 0 ivZero := list_headD_eq_getD_zero c.2.2 ivZero
  have hmass_le : (S : ℝ) * (∑ j ∈ Finset.Ico k (k + 1), ∫ x, pwPiece eCert GCert j x) ≤ (wHi : ℝ) := by
    rw [hmass_eq]; dsimp [wHi]; rw [hhead_eq]; exact hm0.2
  have hw0 : 0 ≤ wHi := by
    have : (0 : ℝ) ≤ (wHi : ℝ) := (mul_nonneg Sr_pos.le hmass0).trans hmass_le
    exact_mod_cast this
  have hmbnd : c.1.natAbs ≤ 8 * S := by
    have hc1 : 0 ≤ c.1 ∧ c.1 ≤ 8 * SI := by rw [hc1_eq]; omega
    have hSI : SI = (S : Int) := rfl
    have hZ : (c.1.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← hSI, Int.natAbs_of_nonneg hc1.1]
      exact hc1.2
    exact Nat.cast_le.mp hZ
  refine ⟨⟨Nat.lt_succ_self k, hk, hhPos, ?_, ?_, hlm_len, hMvalid, hmass_le, hw0⟩, hmbnd⟩
  · rw [hm_eq, hh_eq]; linarith
  · rw [hm_eq, hh_eq]; linarith

theorem leafNode_valid {k : ℕ} (hk : k < N_SEGS) :
    NodeValid N_SEGS eCert GCert (makeLeafNodeFast k (getKnot k) (getKnot (k + 1)) (getHeight k) (getHeight (k + 1))) ∧
    (makeLeafNodeFast k (getKnot k) (getKnot (k + 1)) (getHeight k) (getHeight (k + 1))).2.2.1.natAbs ≤ 8 * S :=
  leafNode_valid_gen hk (getKnot k) (getKnot (k + 1)) (getHeight k) (getHeight (k + 1))
    (certDataValid.2.2.2.2.1 k hk.le) (certDataValid.2.2.2.2.1 (k + 1) hk)
    (certDataValid.2.2.2.2.2.1 k hk.le) (certDataValid.2.2.2.2.2.1 (k + 1) hk)
    (getKnot_sub_even k)
    (certDataValid.2.2.2.2.2.2.1 k hk.le) (certDataValid.2.2.2.2.2.2.1 (k + 1) hk)

private lemma leafRec_eq (k : ℕ) :
    let r0 := getDataRec k
    let r1 := getDataRec (Nat.add k 1)
    let a := Int.mul (Int.ofNat r0.1) SHIFT_D_MUL
    let b := Int.mul (Int.ofNat r1.1) SHIFT_D_MUL
    let h0 := (r0.2.2.1, Int.add r0.2.2.1 (Int.ofNat r0.2.2.2.1))
    let h1 := (r1.2.2.1, Int.add r1.2.2.1 (Int.ofNat r1.2.2.2.1))
    (makeLeafNodeFast k a b h0 h1, 0, 0) =
    (makeLeafNodeFast k (getKnot k) (getKnot (k + 1)) (getHeight k) (getHeight (k + 1)), 0, 0) := by
  dsimp only [getKnot, getHeight]

private lemma getTree_leaf {id : ℕ} (hge : N_INT ≤ id) :
    ∃ k < N_SEGS,
      getTree id = (makeLeafNodeFast k (getKnot k) (getKnot (k + 1)) (getHeight k) (getHeight (k + 1)), 0, 0) := by
  unfold getTree
  rw [Nat.ble_eq.mpr hge]
  dsimp only
  generalize Nat.sub id N_INT = d
  cases hkd : Nat.ble N_SEGS d with
  | false =>
    refine ⟨d, ?_, leafRec_eq d⟩
    by_contra hc
    have := Nat.ble_eq.mpr (Nat.le_of_not_lt hc)
    rw [this] at hkd; cases hkd
  | true =>
    exact ⟨0, by decide, leafRec_eq 0⟩

theorem certTreeValid_by_span : ∀ (span : ℕ) (id : ℕ),
    (getTree id).1.2.1 - (getTree id).1.1 ≤ span →
    NodeValid N_SEGS eCert GCert (getTree id).1 ∧
    (getTree id).1.2.2.1.natAbs ≤ 8 * S ∧
    ((getTree id).1.2.1 ≠ (getTree id).1.1 + 1 →
      (getTree (getTree id).2.1).1.1 = (getTree id).1.1 ∧
      (getTree (getTree id).2.1).1.2.1 = (getTree (getTree id).2.2).1.1 ∧
      (getTree (getTree id).2.2).1.2.1 = (getTree id).1.2.1) := by
  intro span
  induction span with
  | zero =>
    intro id hspan
    by_cases hid : id < N_INT
    · obtain ⟨_, hchk⟩ := internalNode_checked id hid
      obtain ⟨hL1, hMid, hR2, hLlt, hRlt⟩ := checkInternalNodeFast_children hchk
      omega
    · obtain ⟨_, _, hleaf⟩ := getTree_leaf (Nat.le_of_not_lt hid)
      rw [hleaf] at hspan
      unfold makeLeafNodeFast at hspan
      dsimp only at hspan; simp only [Nat.add_eq] at hspan; omega
  | succ span ih =>
    intro id hspan
    by_cases hid : id < N_INT
    · obtain ⟨hmbnd, hchk⟩ := internalNode_checked id hid
      obtain ⟨hL1, hMid, hR2, hLlt, hRlt⟩ := checkInternalNodeFast_children hchk
      have hspanL : (getTree (getTree id).2.1).1.2.1 - (getTree (getTree id).2.1).1.1 ≤ span := by omega
      have hspanR : (getTree (getTree id).2.2).1.2.1 - (getTree (getTree id).2.2).1.1 ≤ span := by omega
      have hL := (ih (getTree id).2.1 hspanL).1
      have hR := (ih (getTree id).2.2 hspanR).1
      exact ⟨checkInternalNodeFast_sound certDataValid hL hR hchk, hmbnd, fun _ => ⟨hL1, hMid, hR2⟩⟩
    · obtain ⟨_, hklt, hleaf⟩ := getTree_leaf (Nat.le_of_not_lt hid)
      rw [hleaf]
      obtain ⟨hNV, hmb⟩ := leafNode_valid hklt
      exact ⟨hNV, hmb, fun hne => absurd (by unfold makeLeafNodeFast; rfl) hne⟩

theorem certTreeValid : TreeValid N_SEGS eCert GCert getTree := fun id =>
  certTreeValid_by_span ((getTree id).1.2.1 - (getTree id).1.1) id le_rfl

theorem certTree_root_bounds : (getTree 0).1.1 = 0 ∧ (getTree 0).1.2.1 = N_SEGS := by
  decide +kernel

end Trace86.Cert

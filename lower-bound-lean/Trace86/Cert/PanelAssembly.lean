module

public import Trace86.Cert.TreeValid
public import Trace86.Cert.Polys
public import Trace86.Cert.PanelTop
import Trace86.Cert.EnergyAssembly


@[expose] public section

open MeasureTheory Set Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

private lemma stepPanelDir_eq (getTree : Nat → TreeNode) (st : PanelState) (goRight : Bool) :
    stepPanelDir getTree st goRight =
      let ab := absorbFarLoopFast getTree st.1 st.2.1 128 st.2.2.2.1 st.2.2.1 []
      let pb := absorbPolysLoop st.1 st.2.1 st.2.2.2.2 ab.1 []
      let hh := st.2.1 / 2
      match goRight with
      | true => (Int.add st.1 hh, hh, l2lShiftHalfFast pb.1 1, ab.2, pb.2)
      | false => (Int.sub st.1 hh, hh, l2lShiftHalfFast pb.1 (-1), ab.2, pb.2) := by
  unfold stepPanelDir; cases st.2.2.2.2 <;> rfl

theorem stepPanelDir_sound {st : PanelState} {fL : ℝ → ℝ} {ws : List ℝ} (goRight : Bool)
    (hhP : 0 < st.2.1) (heven : st.2.1 % 2 = 0)
    (hmLo : 0 ≤ st.1 - st.2.1) (hmHi : st.1 + st.2.1 ≤ 8 * SI)
    (hlen : st.2.2.2.2.length = ws.length)
    (hws : ∀ i < st.2.2.2.2.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (st.2.2.2.2.getD i ([], ivZero)).2)
    (hlog : ∀ i < st.2.2.2.2.length, (polyShift (st.2.2.2.2.getD i ([], ivZero)).1 st.1 st.2.1).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hL : LocalPolyEncl fL ((st.1 : ℝ) / S) ((st.2.1 : ℝ) / S) st.2.2.1) :
    let st' := stepPanelDir getTree st goRight
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      0 < st'.2.1 ∧ 0 ≤ st'.1 - st'.2.1 ∧ st'.1 + st'.2.1 ≤ 8 * SI ∧
      st'.2.1 = st.2.1 / 2 ∧
      st'.2.2.2.2.length = remWs.length ∧
      (∀ i < st'.2.2.2.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (st'.2.2.2.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ st'.2.2.2.2, p ∈ st.2.2.2.2) ∧
      LocalPolyEncl fL' ((st'.1 : ℝ) / S) ((st'.2.1 : ℝ) / S) st'.2.2.1 ∧
      ∀ x : ℝ, fL' x + nodesNegTwoPot eCert GCert getTree st'.2.2.2.1 x -
          ∑ i ∈ Finset.range st'.2.2.2.2.length, remWs.getD i 0 * Real.log |evalHighToLow (st'.2.2.2.2.getD i ([], ivZero)).1 x| =
        fL x + nodesNegTwoPot eCert GCert getTree st.2.2.2.1 x -
          ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := by
  have hmPbnd : st.1.natAbs ≤ 8 * S := by
    have hSI : SI = (S : Int) := rfl
    have hZ : (st.1.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← hSI]; omega
    exact Nat.cast_le.mp hZ
  obtain ⟨fL1, hL1, hEq1⟩ := absorbFarLoopFast_sound certDataValid certTreeValid hhP hmPbnd 128 st.2.2.2.1 fL st.2.2.1 [] hL
  set ab := absorbFarLoopFast getTree st.1 st.2.1 128 st.2.2.2.1 st.2.2.1 []
  obtain ⟨fL2, remWs, hRLen, hRWs, hRMem, hL2, hEq2⟩ :=
    absorbPolysLoop_sound st.2.2.2.2 ws fL1 ab.1 [] [] hlen rfl hws hlog (fun _ h => absurd h (Nat.not_lt_zero _)) hL1
  have hRMem' : ∀ p ∈ (absorbPolysLoop st.1 st.2.1 st.2.2.2.2 ab.1 []).2, p ∈ st.2.2.2.2 := fun p hp => by simpa using hRMem p hp
  have h2h : 2 * (st.2.1 / 2) = st.2.1 := by omega
  have hhalfR : ((st.2.1 / 2 : Int) : ℝ) / S = ((st.2.1 : ℝ) / S) / 2 := by
    have : (2 : ℝ) * ((st.2.1 / 2 : Int) : ℝ) = (st.2.1 : ℝ) := by exact_mod_cast h2h
    field_simp [Sr_pos.ne']; linarith
  have hEqComb : ∀ x : ℝ, fL2 x + nodesNegTwoPot eCert GCert getTree ab.2 x -
      ∑ i ∈ Finset.range (absorbPolysLoop st.1 st.2.1 st.2.2.2.2 ab.1 []).2.length,
        remWs.getD i 0 * Real.log |evalHighToLow ((absorbPolysLoop st.1 st.2.1 st.2.2.2.2 ab.1 []).2.getD i ([], ivZero)).1 x| =
      fL x + nodesNegTwoPot eCert GCert getTree st.2.2.2.1 x -
      ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := by
    intro x
    have h1 : fL1 x + nodesNegTwoPot eCert GCert getTree ab.2 x = fL x + nodesNegTwoPot eCert GCert getTree st.2.2.2.1 x := by
      simpa [ab] using hEq1 x
    have h2 := hEq2 x; simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero] at h2
    linarith
  dsimp only
  rw [stepPanelDir_eq]
  cases goRight with
  | false =>
    dsimp only
    refine ⟨fL2, remWs, by omega, by change 0 ≤ st.1 - st.2.1 / 2 - st.2.1 / 2; omega,
            by change st.1 - st.2.1 / 2 + st.2.1 / 2 ≤ 8 * SI; omega, rfl, hRLen, hRWs, hRMem', ?_, hEqComb⟩
    have hLL := l2lShiftHalfFast_sound (sign := -1) (Or.inr rfl) hL2
    have hmL : ((Int.sub st.1 (st.2.1 / 2) : Int) : ℝ) / S =
        (st.1 : ℝ) / S + ((-1 : Int) : ℝ) * (((st.2.1 : ℝ) / S) / 2) := by
      change ((st.1 - st.2.1 / 2 : Int) : ℝ) / S = _
      push_cast; rw [sub_div, hhalfR]; ring
    rw [hmL, hhalfR]; exact hLL
  | true =>
    dsimp only
    refine ⟨fL2, remWs, by omega, by change 0 ≤ st.1 + st.2.1 / 2 - st.2.1 / 2; omega,
            by change st.1 + st.2.1 / 2 + st.2.1 / 2 ≤ 8 * SI; omega, rfl, hRLen, hRWs, hRMem', ?_, hEqComb⟩
    have hLR := l2lShiftHalfFast_sound (sign := 1) (Or.inl rfl) hL2
    have hmR : ((Int.add st.1 (st.2.1 / 2) : Int) : ℝ) / S =
        (st.1 : ℝ) / S + ((1 : Int) : ℝ) * (((st.2.1 : ℝ) / S) / 2) := by
      change ((st.1 + st.2.1 / 2 : Int) : ℝ) / S = _
      push_cast; rw [add_div, hhalfR]; ring
    rw [hmR, hhalfR]; exact hLR

theorem followPanelPath_sound : ∀ (path : List Bool) (st : PanelState) (fL : ℝ → ℝ) (ws : List ℝ),
    0 < st.2.1 → st.2.1 % ((2 ^ path.length : Nat) : Int) = 0 →
    0 ≤ st.1 - st.2.1 → st.1 + st.2.1 ≤ 8 * SI →
    st.2.2.2.2.length = ws.length →
    (∀ i < st.2.2.2.2.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (st.2.2.2.2.getD i ([], ivZero)).2) →
    (∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < st.2.2.2.2.length, (polyShift (st.2.2.2.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
    LocalPolyEncl fL ((st.1 : ℝ) / S) ((st.2.1 : ℝ) / S) st.2.2.1 →
    let st' := followPanelPath getTree st path
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      0 < st'.2.1 ∧ 0 ≤ st'.1 - st'.2.1 ∧ st'.1 + st'.2.1 ≤ 8 * SI ∧
      st'.2.2.2.2.length = remWs.length ∧
      (∀ i < st'.2.2.2.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (st'.2.2.2.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ st'.2.2.2.2, p ∈ st.2.2.2.2) ∧
      LocalPolyEncl fL' ((st'.1 : ℝ) / S) ((st'.2.1 : ℝ) / S) st'.2.2.1 ∧
      ∀ x : ℝ, fL' x + nodesNegTwoPot eCert GCert getTree st'.2.2.2.1 x -
          ∑ i ∈ Finset.range st'.2.2.2.2.length, remWs.getD i 0 * Real.log |evalHighToLow (st'.2.2.2.2.getD i ([], ivZero)).1 x| =
        fL x + nodesNegTwoPot eCert GCert getTree st.2.2.2.1 x -
          ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := by
  intro path
  induction path with
  | nil =>
    intro st fL ws hh _ hlo hhi hlen hws _ hL
    exact ⟨fL, ws, hh, hlo, hhi, hlen, hws, fun _ hp => hp, hL, fun _ => rfl⟩
  | cons d ds ih =>
    intro st fL ws hh hdiv hlo hhi hlen hws hlogAll hL
    have hpow : ((2 ^ (d :: ds).length : Nat) : Int) = 2 * ((2 ^ ds.length : Nat) : Int) := by
      simp [List.length_cons, pow_succ, mul_comm]
    rw [hpow] at hdiv
    obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr hdiv
    have heven : st.2.1 % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp ⟨((2 ^ ds.length : Nat) : Int) * q, by rw [hq]; ring⟩
    have hmPbnd : st.1.natAbs ≤ 8 * S := by
      have hSI : SI = (S : Int) := rfl
      have hZ : (st.1.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← hSI]; omega
      exact Nat.cast_le.mp hZ
    have hhLe4 : st.2.1 ≤ 4 * SI := by omega
    obtain ⟨fL1, ws1, hh1, hlo1, hhi1, hhalf, hlen1, hws1, hmem1, hL1, hEq1⟩ :=
      stepPanelDir_sound d hh heven hlo hhi hlen hws (hlogAll st.1 st.2.1 hmPbnd hh hhLe4) hL
    have hdiv1 : (stepPanelDir getTree st d).2.1 % ((2 ^ ds.length : Nat) : Int) = 0 := by
      rw [hhalf]
      apply Int.dvd_iff_emod_eq_zero.mp
      refine ⟨q, ?_⟩
      rw [hq, mul_assoc, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
    have hlogAll1 : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
        ∀ i < (stepPanelDir getTree st d).2.2.2.2.length,
          (polyShift ((stepPanelDir getTree st d).2.2.2.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
      intro m h hm hh' hh4 i hi
      have hmem : (stepPanelDir getTree st d).2.2.2.2[i]'hi ∈ st.2.2.2.2 := hmem1 _ (List.getElem_mem hi)
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hget : st.2.2.2.2.getD k ([], ivZero) = (stepPanelDir getTree st d).2.2.2.2.getD i ([], ivZero) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some, hkeq]
      rw [← hget]; exact hlogAll m h hm hh' hh4 k hk
    obtain ⟨fL2, ws2, hh2, hlo2, hhi2, hlen2, hws2, hmem2, hL2, hEq2⟩ :=
      ih (stepPanelDir getTree st d) fL1 ws1 hh1 hdiv1 hlo1 hhi1 hlen1 hws1 hlogAll1 hL1
    exact ⟨fL2, ws2, hh2, hlo2, hhi2, hlen2, hws2, fun p hp => hmem1 p (hmem2 p hp), hL2,
      fun x => by dsimp only [followPanelPath]; rw [hEq2 x, hEq1 x]⟩

theorem checkPanelTopTile_extract : ∀ (n : ℕ), checkPanelTopTile n = true →
    ∀ i < n,
      (panelShardPath i).length ≤ 12 ∧
      (if i = 63 then (panelShardState i).1 + (panelShardState i).2.1 = 8 * SI
       else (panelShardState i).1 + (panelShardState i).2.1 =
            (panelShardState (i + 1)).1 - (panelShardState (i + 1)).2.1) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro hchk i hi
    unfold checkPanelTopTile at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hLen, hTile⟩, hRest⟩ := hchk
    by_cases hni : i = n
    · subst hni
      refine ⟨hLen, ?_⟩
      by_cases h63 : i = 63
      · subst h63; simpa using hTile
      · have hne : (i == 63) = false := beq_false_of_ne h63
        rw [ite_eq_right h63]; rw [ite_eq_right (by simp [hne])] at hTile
        simpa using hTile
    · exact ih hRest i (by omega)

theorem root_nodesNegTwoPot (x : ℝ) :
    nodesNegTwoPot eCert GCert getTree [0] x =
      (-2) * ∫ y, Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y := by
  rw [nodesNegTwoPot_cons, nodesNegTwoPot_nil, add_zero, panelTop_root_tree.1, panelTop_root_tree.2,
      Nat.Ico_zero_eq_range]
  apply congrArg ((-2 : ℝ) * ·)
  have hfun : (fun y => Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y) =
      fun y => ∑ k ∈ Finset.range N_SEGS, Real.log |x - y| * pwPiece eCert GCert k y := by
    funext y; rw [pwLin_eq_sum_pwPiece, Finset.mul_sum]
  rw [hfun, integral_finsetSum]
  intro k hk
  have hlog : (fun y => Real.log |x - y| * pwPiece eCert GCert k y) =
      fun y => Real.log (y - x) * pwPiece eCert GCert k y := by
    funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
  rw [hlog, mul_pwPiece_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    ((intervalIntegrable_iff_integrableOn_Ico_of_le (certDataValid.1 k (Finset.mem_range.mp hk)).le).mp
      ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff eCert GCert k).continuousOn))

theorem exists_panelShard_cover (x : ℝ) (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    ∃ i < 64,
      (((panelShardState i).1 : ℝ) / S) - (((panelShardState i).2.1 : ℝ) / S) ≤ x ∧
      x ≤ (((panelShardState i).1 : ℝ) / S) + (((panelShardState i).2.1 : ℝ) / S) := by
  have htop := checkPanelTopTile_extract 64 panelTop_tile_ok
  suffices ∀ (k : ℕ), k ≤ 64 →
      x ≤ (((panelShardState (k - 1)).1 : ℝ) / S) + (((panelShardState (k - 1)).2.1 : ℝ) / S) →
      0 < k →
      ∃ i < k,
        (((panelShardState i).1 : ℝ) / S) - (((panelShardState i).2.1 : ℝ) / S) ≤ x ∧
        x ≤ (((panelShardState i).1 : ℝ) / S) + (((panelShardState i).2.1 : ℝ) / S) by
    have h63 := (htop 63 (by omega)).2
    simp only [↓reduceIte] at h63
    have hhi63 : (((panelShardState 63).1 : ℝ) / S) + (((panelShardState 63).2.1 : ℝ) / S) = 8 := by
      rw [← add_div]
      have hR : (((panelShardState 63).1 + (panelShardState 63).2.1 : Int) : ℝ) = ((8 * SI : Int) : ℝ) := by
        exact_mod_cast h63
      push_cast at hR; rw [SI_cast] at hR; rw [hR]; field_simp [Sr_pos.ne']
    exact this 64 le_rfl (by linarith) (by omega)
  intro k
  induction k with
  | zero => intro _ _ h0; omega
  | succ k ih =>
    intro hk64 hxhi _
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, Nat.zero_lt_one, ?_, hxhi⟩
      have h0 : (((panelShardState 0).1 : ℝ) / S) - (((panelShardState 0).2.1 : ℝ) / S) = 0 := by
        rw [← sub_div]
        have hsub : (panelShardState 0).1 - (panelShardState 0).2.1 = 0 := panelTop_start_zero
        have hR : (((panelShardState 0).1 - (panelShardState 0).2.1 : Int) : ℝ) = 0 := by exact_mod_cast hsub
        push_cast at hR; rw [hR, zero_div]
      linarith
    · by_cases hge : (((panelShardState k).1 : ℝ) / S) - (((panelShardState k).2.1 : ℝ) / S) ≤ x
      · exact ⟨k, Nat.lt_succ_self k, hge, hxhi⟩
      · have htile := (htop (k - 1) (by omega)).2
        have hne63 : k - 1 ≠ 63 := by omega
        rw [ite_eq_right hne63, show k - 1 + 1 = k by omega] at htile
        have htileR : (((panelShardState (k - 1)).1 : ℝ) / S) + (((panelShardState (k - 1)).2.1 : ℝ) / S) =
            (((panelShardState k).1 : ℝ) / S) - (((panelShardState k).2.1 : ℝ) / S) := by
          rw [← add_div, ← sub_div]
          have hR : (((panelShardState (k - 1)).1 + (panelShardState (k - 1)).2.1 : Int) : ℝ) =
              (((panelShardState k).1 - (panelShardState k).2.1 : Int) : ℝ) := by exact_mod_cast htile
          push_cast at hR; rw [hR]
        obtain ⟨i, hik, h1, h2⟩ := ih (by omega) (by linarith) (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩

theorem cert_aux_pos_on_0_8 {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8)
    (hQne : ∀ j : Fin 17, evalR (certQ j) x ≠ 0) :
    0 < (eLoCert - targetCert) + x -
      2 * (∫ y, Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y) -
      ∑ j : Fin 17, certW j * Real.log |evalR (certQ j) x| := by
  obtain ⟨i, hi64, hxLo, hxHi⟩ := exists_panelShard_cover x hx0 hx8
  have hDesc := panelShard_desc i hi64
  have hLen := (checkPanelTopTile_extract 64 panelTop_tile_ok i hi64).1
  have hroot_div : (4 * SI) % ((2 ^ (panelShardPath i).length : Nat) : Int) = 0 := by
    have hpow_dvd : (2 ^ (panelShardPath i).length : Nat) ∣ 4 * S := by
      have h1 : (2 ^ (panelShardPath i).length : Nat) ∣ 2 ^ 12 := Nat.pow_dvd_pow 2 hLen
      have h2 : 2 ^ 12 ∣ 4 * S := by decide +kernel
      exact dvd_trans h1 h2
    have hSI : SI = (S : Int) := rfl
    rw [hSI]
    exact Int.dvd_iff_emod_eq_zero.mp (by exact_mod_cast hpow_dvd)
  have hroot_hh : (0 : Int) < 4 * SI := by decide +kernel
  have hws : ∀ k < certPolys.length,
      0 ≤ certWList.getD k 0 ∧ InIv (certWList.getD k 0) (certPolys.getD k ([], ivZero)).2 := by
    intro k hk
    have hk17 : k < 17 := hk
    rw [certWList_getD ⟨k, hk17⟩]
    exact ⟨certW_nonneg ⟨k, hk17⟩, certW_inIv ⟨k, hk17⟩⟩
  have hne_list : ∀ k < certPolys.length, evalHighToLow (certPolys.getD k ([], ivZero)).1 x ≠ 0 := by
    intro k hk
    rw [← evalR_polyFromHighToLow]
    exact hQne ⟨k, hk⟩
  obtain ⟨fL, remWs, hhP, hmLo, hmHi, hRLen, hRWs, hRMem, hL, hPotEq⟩ :=
    followPanelPath_sound (panelShardPath i) rootPanelState (fun _ => 0) certWList
      hroot_hh hroot_div (by dsimp [rootPanelState]; omega) (by dsimp [rootPanelState]; omega)
      (by dsimp [rootPanelState]; rw [certPolys_length, certWList_length]) hws certPolys_hlogAll (LocalPolyEncl_zero _ _)
  rw [hDesc] at hhP hmLo hmHi hRLen hRWs hRMem hL hPotEq
  have hidxMap : ∀ k < (panelShardState i).2.2.2.2.length,
      ∃ j < certPolys.length, certPolys.getD j ([], ivZero) = (panelShardState i).2.2.2.2.getD k ([], ivZero) := fun k hk => by
    have hmem : (panelShardState i).2.2.2.2[k]'hk ∈ certPolys := hRMem _ (List.getElem_mem hk)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨j, hj, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, Option.getD_some, hjeq]
  have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ k < (panelShardState i).2.2.2.2.length,
        (polyShift ((panelShardState i).2.2.2.2.getD k ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
    intro m h hm hh1 hh4 k hk; obtain ⟨j, hj, hjeq⟩ := hidxMap k hk; rw [← hjeq]; exact certPolys_hlogAll m h hm hh1 hh4 j hj
  have hne_rem : ∀ k < (panelShardState i).2.2.2.2.length, evalHighToLow ((panelShardState i).2.2.2.2.getD k ([], ivZero)).1 x ≠ 0 := by
    intro k hk; obtain ⟨j, hj, hjeq⟩ := hidxMap k hk; rw [← hjeq]; exact hne_list j hj
  have hpos := verifyPanelTreeFast_sound certDataValid certTreeValid
    (getKS := getKS) (fun _ _ => ⟨rfl, rfl⟩) cBaseIv_sound
    hRLen hRWs hlogRem
    28 (panelShardState i).1 (panelShardState i).2.1 fL (panelShardState i).2.2.1
    (panelShardState i).2.2.2.1 (panelShardCmds i) hhP hmLo hmHi hL (panelShard_ok i hi64)
    x hxLo hxHi hne_rem
  have hpot := hPotEq x
  dsimp [rootPanelState] at hpot
  rw [zero_add, root_nodesNegTwoPot] at hpot
  have hsum_eq : ∑ k ∈ Finset.range certPolys.length,
      certWList.getD k 0 * Real.log |evalHighToLow (certPolys.getD k ([], ivZero)).1 x| =
      ∑ j : Fin 17, certW j * Real.log |evalR (certQ j) x| := by
    rw [certPolys_length, ← Fin.sum_univ_eq_sum_range (fun k =>
      certWList.getD k 0 * Real.log |evalHighToLow (certPolys.getD k ([], ivZero)).1 x|)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [certWList_getD j, ← evalR_polyFromHighToLow]; rfl
  linarith

end Trace86.Cert

module

public import Trace86.FmmPanelSound5
public import Trace86.FmmPolyAbsorbSound2


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem absorbFarLoop_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (fuel : ℕ) (stack : List Nat) (fL : ℝ → ℝ) (L : LocalPoly) (nearRev : List Nat),
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbFarLoop getTree mP hP fuel stack L nearRev
      ∃ fL' : ℝ → ℝ,
        LocalPolyEncl fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x + nodesNegTwoPot e G getTree res.2 x =
          fL x + nodesNegTwoPot e G getTree (nearRev.reverse ++ stack) x := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack fL L nearRev hL
    exact ⟨fL, hL, fun _ => rfl⟩
  | succ fuel ih =>
    intro stack fL L nearRev hL
    cases stack with
    | nil =>
      exact ⟨fL, hL, fun x => by simp [absorbFarLoop]⟩
    | cons idB rest =>
      unfold absorbFarLoop
      dsimp only
      obtain ⟨hVB, hmB, hChB⟩ := hT idB
      split_ifs with hsep hleaf hbig
      · have hAdBnd : (mP - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
          have h1 : (mP - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hL1 := addM2LToLocal_sound hD hhP hL hVB hsep hAdBnd
        obtain ⟨fL', hL', hEq⟩ := ih rest _ (addM2LToLocal L mP hP (getTree idB).1) nearRev hL1
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append, nodesNegTwoPot_cons]
        ring
      · obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
            nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]
        ring
      · have hnotLeaf : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by
          simpa [beq_iff_eq] using hleaf
        obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeaf
        have hLlo := (hT (getTree idB).2.1).1.1
        have hRlo := (hT (getTree idB).2.2).1.1
        obtain ⟨fL', hL', hEq⟩ := ih ((getTree idB).2.1 :: (getTree idB).2.2 :: rest) fL L nearRev hL
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append,
            nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_cons]
        have hsplit : ∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y =
            (∑ k ∈ Finset.Ico (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1,
              ∫ y, Real.log |x - y| * pwPiece e G k y) +
            (∑ k ∈ Finset.Ico (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1,
              ∫ y, Real.log |x - y| * pwPiece e G k y) := by
          rw [← hL1, ← hR2, ← hMid]
          exact (Finset.sum_Ico_consecutive (fun k => ∫ y, Real.log |x - y| * pwPiece e G k y) hLlo.le (hMid.le.trans hRlo.le)).symm
        rw [hsplit]; ring
      · obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
            nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]
        ring

noncomputable def runsNegTwoPot (e G : ℕ → ℝ) (runs : List (Nat × Nat)) (x : ℝ) : ℝ :=
  runs.foldl (fun acc r => acc + (-2) * ∑ k ∈ Finset.Ico r.1 r.2, ∫ y, Real.log |x - y| * pwPiece e G k y) 0

theorem runsNegTwoPot_nil (e G : ℕ → ℝ) (x : ℝ) : runsNegTwoPot e G [] x = 0 := rfl

theorem runsNegTwoPot_cons (e G : ℕ → ℝ) (r : Nat × Nat) (rs : List (Nat × Nat)) (x : ℝ) :
    runsNegTwoPot e G (r :: rs) x =
      (-2) * (∑ k ∈ Finset.Ico r.1 r.2, ∫ y, Real.log |x - y| * pwPiece e G k y) +
      runsNegTwoPot e G rs x := by
  suffices ∀ (l : List (Nat × Nat)) (a : ℝ),
      l.foldl (fun acc p => acc + (-2) * ∑ k ∈ Finset.Ico p.1 p.2, ∫ y, Real.log |x - y| * pwPiece e G k y) a =
      a + l.foldl (fun acc p => acc + (-2) * ∑ k ∈ Finset.Ico p.1 p.2, ∫ y, Real.log |x - y| * pwPiece e G k y) 0 by
    unfold runsNegTwoPot; simp only [List.foldl_cons, zero_add]; exact this rs _
  intro l; induction l with
  | nil => intro a; simp
  | cons p ps ih => intro a; simp only [List.foldl_cons, zero_add]; rw [ih, ih ((-2) * _)]; ring

theorem mergeNodeRunsGo_sound (e G : ℕ → ℝ) (getTree : Nat → TreeNode) :
    ∀ (xs : List Nat) (r0 r1 : Nat), r0 < r1 →
      (mergeNodeRunsGo getTree r0 r1 xs).1 = true →
      ∀ x : ℝ, runsNegTwoPot e G (mergeNodeRunsGo getTree r0 r1 xs).2 x =
        (-2) * (∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
        nodesNegTwoPot e G getTree xs x := by
  intro xs
  induction xs with
  | nil =>
    intro r0 r1 _ _ x
    simp [mergeNodeRunsGo, runsNegTwoPot_cons, runsNegTwoPot_nil, nodesNegTwoPot_nil]
  | cons idB rest ih =>
    intro r0 r1 h01 hok x
    unfold mergeNodeRunsGo at hok ⊢
    dsimp only at hok ⊢
    by_cases hbad : (!(decide ((getTree idB).1.1 < (getTree idB).1.2.1))) = true
    · rw [ite_eq_left hbad] at hok; simp at hok
    rw [ite_eq_right hbad] at hok ⊢
    have hlo_lt : (getTree idB).1.1 < (getTree idB).1.2.1 := by by_contra hc; apply hbad; simp [hc]
    by_cases hmerge : ((getTree idB).1.1 == r1) = true
    · rw [ite_eq_left hmerge] at hok ⊢
      simp only [beq_iff_eq] at hmerge
      have hrec := ih r0 (getTree idB).1.2.1 (by omega) hok x
      rw [hrec, nodesNegTwoPot_cons]
      have hsplit : ∑ k ∈ Finset.Ico r0 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y =
          (∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
          (∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) := by
        rw [← hmerge]; exact (Finset.sum_Ico_consecutive _ (by omega) hlo_lt.le).symm
      rw [hsplit]; ring
    · rw [ite_eq_right hmerge] at hok ⊢
      by_cases hsep : r1 < (getTree idB).1.1
      · rw [ite_eq_left hsep] at hok ⊢
        cases hsub : mergeNodeRunsGo getTree (getTree idB).1.1 (getTree idB).1.2.1 rest with
        | mk ok tail =>
          cases ok with
          | false => rw [hsub] at hok; simp at hok
          | true =>
            rw [hsub] at hok; dsimp only at hok ⊢
            have hrec := ih (getTree idB).1.1 (getTree idB).1.2.1 hlo_lt (by rw [hsub]) x
            rw [hsub] at hrec; dsimp only at hrec
            rw [runsNegTwoPot_cons, hrec, nodesNegTwoPot_cons]
      · rw [ite_eq_right hsep] at hok; simp at hok

theorem mergeNodeRuns_sound (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (xs : List Nat)
    (hok : (mergeNodeRuns getTree xs).1 = true) (x : ℝ) :
    runsNegTwoPot e G (mergeNodeRuns getTree xs).2 x = nodesNegTwoPot e G getTree xs x := by
  cases xs with
  | nil => simp [mergeNodeRuns, runsNegTwoPot_nil, nodesNegTwoPot_nil]
  | cons idB rest =>
    unfold mergeNodeRuns at hok ⊢
    dsimp only at hok ⊢
    by_cases hbad : (!(decide ((getTree idB).1.1 < (getTree idB).1.2.1))) = true
    · rw [ite_eq_left hbad] at hok; simp at hok
    · rw [ite_eq_right hbad] at hok ⊢
      have hlo_lt : (getTree idB).1.1 < (getTree idB).1.2.1 := by by_contra hc; apply hbad; simp [hc]
      rw [mergeNodeRunsGo_sound e G getTree rest _ _ hlo_lt hok x, nodesNegTwoPot_cons]

theorem evalRunHkLoop_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {mP hP : Int} (hh : 0 < hP) (hhHalf : 2 * hP ≤ SI) (hmPbnd : mP.natAbs ≤ 8 * S)
    {r0 r1 : ℕ} (h1N : r1 ≤ N) :
    ∀ (n i0 : ℕ) (fAcc : ℝ → ℝ) (acc : Poly3),
      r0 ≤ i0 → i0 + n ≤ r1 + 1 →
      Poly3Encl fAcc ((mP : ℝ) / S) ((hP : ℝ) / S) acc →
      Poly3Encl
        (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + n),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i)))
        ((mP : ℝ) / S) ((hP : ℝ) / S)
        (evalRunHkLoop getKnot getSlope mP hP r0 r1 n i0 acc) := by
  intro n
  induction n with
  | zero => intro i0 fAcc acc _ _ hacc; simpa [evalRunHkLoop] using hacc
  | succ n ih =>
    intro i0 fAcc acc hr0i hi0n hacc
    have hi0N : i0 ≤ N := by omega
    have hsR : InIv (if i0 < r1 then slope e G i0 else 0) (if i0 < r1 then getSlope i0 else ivZero) := by
      split_ifs with h1
      · exact hD.2.2.2.2.2.2.2 i0 (by omega)
      · exact InIv_zero
    have hsL : InIv (if r0 < i0 then slope e G (i0 - 1) else 0) (if r0 < i0 then getSlope (i0 - 1) else ivZero) := by
      split_ifs with h1
      · exact hD.2.2.2.2.2.2.2 (i0 - 1) (by omega)
      · exact InIv_zero
    have hwHk := InIv_scaleInt (-2) (InIv_sub hsR hsL)
    have hkb := hD.2.2.2.2.2.1 i0 hi0N
    have hbnd : (getKnot i0 - mP).natAbs < S * 2 ^ 128 := by
      have hSI : SI = (S : Int) := rfl
      have h1 : (getKnot i0 - mP).natAbs ≤ 16 * S := by omega
      have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
      exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
    have hHk0 := hkDeg3OnPanel_sound (eS := getKnot i0) hh hhHalf hbnd
    have hHk_sym : Poly3Encl (fun x => Hk (x - e i0)) ((mP : ℝ) / S) ((hP : ℝ) / S)
        (hkDeg3OnPanel (getKnot i0) mP hP) := by
      intro u hu
      obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := hHk0 u hu
      refine ⟨c0, c1, c2, c3, h0, h1, h2, h3, ?_⟩
      dsimp only; rw [hD.2.2.2.2.1 i0 hi0N, ← Hk_neg, neg_sub]; exact heq
    have hterm := Poly3Encl_mulIv hwHk hHk_sym
    have hadd : Poly3Encl
        (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
        ((mP : ℝ) / S) ((hP : ℝ) / S)
        (poly3Add acc (poly3MulIv (ivScaleInt (ivSub (if i0 < r1 then getSlope i0 else ivZero) (if r0 < i0 then getSlope (i0 - 1) else ivZero)) (-2)) (hkDeg3OnPanel (getKnot i0) mP hP))) := by
      intro u hu
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ha⟩ := hacc u hu
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb⟩ := hterm u hu
      refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, ?_⟩
      dsimp only at hb ⊢; push_cast at hb; rw [ha, ← mul_assoc, hb]; ring
    have hrec := ih (i0 + 1) _ _ (by omega) (by omega) hadd
    unfold evalRunHkLoop; dsimp only
    convert hrec using 1
    funext x
    rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]
    ring

theorem evalRunsLoop_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {mP hP : Int} (hh : 0 < hP) (hhHalf : 2 * hP ≤ SI) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (runs : List (Nat × Nat)) (fAcc : ℝ → ℝ) (acc : Poly3),
      Poly3Encl fAcc ((mP : ℝ) / S) ((hP : ℝ) / S) acc →
      (evalRunsLoop getKnot getHeight getSlope mP hP N runs acc).1 = true →
      Poly3Encl (fun x => fAcc x + runsNegTwoPot e G runs x) ((mP : ℝ) / S) ((hP : ℝ) / S)
        (evalRunsLoop getKnot getHeight getSlope mP hP N runs acc).2 := by
  intro runs
  induction runs with
  | nil => intro fAcc acc hacc _; simpa [evalRunsLoop, runsNegTwoPot_nil] using hacc
  | cons r rest ih =>
    rcases r with ⟨r0, r1⟩
    intro fAcc acc hacc hok
    unfold evalRunsLoop at hok ⊢
    dsimp only at hok ⊢
    by_cases hbad : (!((decide (r0 = 0) || decide ((getKnot r0 - mP).natAbs > hP.natAbs)) &&
        (decide (r1 ≥ N) || decide ((getKnot r1 - mP).natAbs > hP.natAbs)) &&
        decide (r0 < r1) && decide (r1 ≤ N))) = true
    · rw [hbad] at hok; simp at hok
    rw [Bool.eq_false_iff.mpr hbad] at hok ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have h01 : r0 < r1 := by by_contra hc; apply hbad; simp [hc]
    have h1N : r1 ≤ N := by by_contra hc; apply hbad; simp [hc]
    have hokA : r0 = 0 ∨ hP.natAbs < (getKnot r0 - mP).natAbs := by
      by_contra hc; push Not at hc; apply hbad; simp [hc.1, show ¬((getKnot r0 - mP).natAbs > hP.natAbs) by omega]
    have hokB : N ≤ r1 ∨ hP.natAbs < (getKnot r1 - mP).natAbs := by
      by_contra hc; push Not at hc; apply hbad; simp [show ¬(r1 ≥ N) by omega, show ¬((getKnot r1 - mP).natAbs > hP.natAbs) by omega]
    have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by
      unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
    have hPolyAdd : ∀ {f g : ℝ → ℝ} {p q : Poly3},
        Poly3Encl f ((mP : ℝ) / S) ((hP : ℝ) / S) p →
        Poly3Encl g ((mP : ℝ) / S) ((hP : ℝ) / S) q →
        Poly3Encl (fun x => f x + g x) ((mP : ℝ) / S) ((hP : ℝ) / S) (poly3Add p q) := fun hf hg u hu => by
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ha⟩ := hf u hu
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb⟩ := hg u hu
      exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by dsimp only; rw [ha, hb]; ring⟩
    set acc1Iv : Poly3 := if r1 < N then poly3Add acc (poly3MulIv (ivScaleInt (getHeight r1) (-2)) (hdDeg3OnPanel (getKnot r1) mP hP)) else acc
    have hacc1 : Poly3Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1)) ((mP : ℝ) / S) ((hP : ℝ) / S) acc1Iv := by
      dsimp only [acc1Iv]
      split_ifs with hlt
      · have hsep : hP.natAbs < (getKnot r1 - mP).natAbs := hokB.resolve_left (by omega)
        have hkb := hD.2.2.2.2.2.1 r1 h1N
        have hbnd : (getKnot r1 - mP).natAbs < S * 2 ^ 128 := by
          have hSI : SI = (S : Int) := rfl
          have h1 : (getKnot r1 - mP).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hHd := hdDeg3OnPanel_sound (eS := getKnot r1) hh hsep hbnd
        have hmul := Poly3Encl_mulIv (InIv_scaleInt (-2) (hD.2.2.2.2.2.2.1 r1 h1N)) hHd
        have hadd := hPolyAdd hacc hmul
        convert hadd using 1; funext x
        rw [hD.2.2.2.2.1 r1 h1N, show (getKnot r1 : ℝ) / S - x = -(x - (getKnot r1 : ℝ) / S) by ring, hHd_neg]
        push_cast; ring
      · have hr1N : r1 = N := by omega
        have hGN : G r1 = 0 := by rw [hr1N]; exact hD.2.2.2.1
        simpa [hGN] using hacc
    set acc2Iv : Poly3 := if 0 < r0 then poly3Add acc1Iv (poly3MulIv (ivScaleInt (getHeight r0) 2) (hdDeg3OnPanel (getKnot r0) mP hP)) else acc1Iv
    have hacc2 : Poly3Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0))
        ((mP : ℝ) / S) ((hP : ℝ) / S) acc2Iv := by
      dsimp only [acc2Iv]
      split_ifs with hpos
      · have hsep : hP.natAbs < (getKnot r0 - mP).natAbs := hokA.resolve_left (by omega)
        have hkb := hD.2.2.2.2.2.1 r0 (by omega)
        have hbnd : (getKnot r0 - mP).natAbs < S * 2 ^ 128 := by
          have hSI : SI = (S : Int) := rfl
          have h1 : (getKnot r0 - mP).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hHd := hdDeg3OnPanel_sound (eS := getKnot r0) hh hsep hbnd
        have hmul := Poly3Encl_mulIv (InIv_scaleInt 2 (hD.2.2.2.2.2.2.1 r0 (by omega))) hHd
        have hadd := hPolyAdd hacc1 hmul
        convert hadd using 1; funext x
        rw [hD.2.2.2.2.1 r0 (by omega), show (getKnot r0 : ℝ) / S - x = -(x - (getKnot r0 : ℝ) / S) by ring, hHd_neg]
        push_cast; ring
      · have hr00 : r0 = 0 := by omega
        have hG0 : G r0 = 0 := by rw [hr00]; exact hD.2.2.1
        simpa [hG0] using hacc1
    have hacc3 := evalRunHkLoop_sound hD hh hhHalf hmPbnd h1N (r1 + 1 - r0) r0 _ acc2Iv le_rfl (by omega) hacc2
    have hacc3' : Poly3Encl (fun x => fAcc x + (-2) * ∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y)
        ((mP : ℝ) / S) ((hP : ℝ) / S)
        (evalRunHkLoop getKnot getSlope mP hP r0 r1 (r1 + 1 - r0) r0 acc2Iv) := by
      convert hacc3 using 1
      funext x
      rw [show r0 + (r1 + 1 - r0) = r1 + 1 by omega, sum_integral_log_mul_pwPiece_run hD.1 h01 h1N x, ← Finset.mul_sum]
      ring
    have hrec := ih _ _ hacc3' hok
    convert hrec using 1
    funext x; rw [runsNegTwoPot_cons]; ring

theorem evalPolysLoop_sound {P : ℝ → Prop} {mP hP : Int} :
    ∀ (polys : List (List Int × Iv)) (ws : List ℝ) (fAcc : ℝ → ℝ) (acc : Poly3),
      polys.length = ws.length →
      (∀ x, P x → ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      (∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2) →
      (∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      Poly3LowerOn P fAcc ((mP : ℝ) / S) ((hP : ℝ) / S) acc →
      Poly3LowerOn P
        (fun x => fAcc x - ∑ i ∈ Finset.range polys.length,
          ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|)
        ((mP : ℝ) / S) ((hP : ℝ) / S)
        (evalPolysLoop mP hP polys acc) := by
  intro polys
  induction polys with
  | nil => intro ws fAcc acc _ _ _ _ hacc; simpa [evalPolysLoop] using hacc
  | cons p ps ih =>
    intro ws fAcc acc hlen hPne hws hlog hacc
    cases ws with
    | nil => simp at hlen
    | cons w0 wrest =>
      have hw0 := hws 0 (Nat.succ_pos _)
      have hlog0 := hlog 0 (Nat.succ_pos _)
      have hp0 := polyDeg3Lower_sound (coeff := p.1) (w := w0) (wIv := p.2) (mP := mP) (hP := hP)
        hw0.1 hw0.2 (fun _ h => h.le) hlog0
      have hp0' : Poly3LowerOn P (fun x => -(w0 * Real.log |evalHighToLow p.1 x|))
          ((mP : ℝ) / S) ((hP : ℝ) / S) (polyDeg3Lower p.1 p.2 mP hP) :=
        fun u hu hPx => hp0 u hu (hPne _ hPx 0 (Nat.succ_pos _))
      have hadd := Poly3LowerOn_add hacc hp0'
      have hrec := ih wrest (fun x => fAcc x + -(w0 * Real.log |evalHighToLow p.1 x|))
        (poly3Add acc (polyDeg3Lower p.1 p.2 mP hP)) (Nat.succ.inj hlen)
        (fun x hPx i hi => hPne x hPx (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
        hadd
      unfold evalPolysLoop
      convert hrec using 1
      funext x
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
      ring

theorem checkLeafPanel_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    {mP hP : Int} (hmPbnd : mP.natAbs ≤ 8 * S)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    {fL : ℝ → ℝ} {Lcur : LocalPoly} {stillNear : List Nat}
    (hL : LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanel getTree getKnot getHeight getSlope polys cBase N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  unfold checkLeafPanel at hok
  dsimp only at hok
  by_cases hhbad : (!(0 < hP) || !(2 * hP ≤ SI)) = true
  · rw [hhbad] at hok; simp at hok
  rw [Bool.eq_false_iff.mpr hhbad] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hhPos : 0 < hP := by by_contra hc; apply hhbad; simp [hc]
  have hhHalf : 2 * hP ≤ SI := by by_contra hc; apply hhbad; simp [hc]
  have hmr : (mergeNodeRuns getTree stillNear).1 = true := by
    by_contra hc; simp [hc] at hok
  simp only [hmr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hL3 := LocalPolyEncl_to_Poly3Encl hL
  set p0Iv : Poly3 :=
    (((ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 - sumAbsHi (Lcur.drop 4),
      (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 + sumAbsHi (Lcur.drop 4)),
     ivAdd (hP, hP) (Lcur.getD 1 ivZero), Lcur.getD 2 ivZero, Lcur.getD 3 ivZero)
  have hp0 : Poly3Encl (fun x => cBaseR + x + fL x) ((mP : ℝ) / S) ((hP : ℝ) / S) p0Iv := by
    intro u hu
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hfeq⟩ := hL3 u hu
    have hc1' := InIv_add (InIv_pt hP) hc1
    dsimp [ivPt] at hc1'
    refine ⟨cBaseR + (mP : ℝ) / S + c0, (hP : ℝ) / S + c1, c2, c3, ?_, hc1', hc2, hc3, ?_⟩
    · have hbase := InIv_add hcBase (InIv_pt mP)
      dsimp [ivPt] at hbase
      rcases hbase with ⟨hb1, hb2⟩; rcases hc0 with ⟨h0a, h0b⟩
      change ((cBase.1 + mP : Int) : ℝ) ≤ _ at hb1
      change _ ≤ ((cBase.2 + mP : Int) : ℝ) at hb2
      refine ⟨?_, ?_⟩
      · change ((((cBase.1 + mP) + (Lcur.getD 0 ivZero).1) - sumAbsHi (Lcur.drop 4) : Int) : ℝ) ≤ _
        push_cast at hb1 h0a ⊢; linarith
      · change _ ≤ ((((cBase.2 + mP) + (Lcur.getD 0 ivZero).2) + sumAbsHi (Lcur.drop 4) : Int) : ℝ)
        push_cast at hb2 h0b ⊢; linarith
    · dsimp only; rw [hfeq]; ring
  have hrun_ok : (evalRunsLoop getKnot getHeight getSlope mP hP N (mergeNodeRuns getTree stillNear).2 p0Iv).1 = true := by
    cases h : (evalRunsLoop getKnot getHeight getSlope mP hP N (mergeNodeRuns getTree stillNear).2 p0Iv).1
    · dsimp only [p0Iv] at h; rw [h] at hok; simp at hok
    · rfl
  simp only [show (evalRunsLoop getKnot getHeight getSlope mP hP N (mergeNodeRuns getTree stillNear).2 p0Iv).1 = true from hrun_ok,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
  have hruns := evalRunsLoop_sound hD hhPos hhHalf hmPbnd (mergeNodeRuns getTree stillNear).2 _ p0Iv hp0 hrun_ok
  have hruns_near : Poly3Encl (fun x => cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x)
      ((mP : ℝ) / S) ((hP : ℝ) / S)
      (evalRunsLoop getKnot getHeight getSlope mP hP N (mergeNodeRuns getTree stillNear).2 p0Iv).2 := by
    convert hruns using 1
    funext x; rw [mergeNodeRuns_sound e G getTree stillNear hmr x]
  have hpolys := evalPolysLoop_sound (P := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0)
    polys ws _ _ hlen (fun _ h => h) hws hlog hruns_near.toLowerOn
  have hhR : 0 < (hP : ℝ) / S := div_pos (by exact_mod_cast hhPos) Sr_pos
  exact cubicMinLo_sound hhR hpolys hok

theorem verifyPanelTree_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlogAll : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    ∀ (fuel : ℕ) (mP hP : Int) (fL : ℝ → ℝ) (L : LocalPoly) (active : List Nat) (bits : List Bool),
      0 < hP → 0 ≤ mP - hP → mP + hP ≤ 8 * SI →
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      (verifyPanelTree getTree getKnot getHeight getSlope polys cBase N fuel mP hP L active bits).1 = true →
      ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
        (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
        0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
          ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  intro fuel
  induction fuel generalizing polys ws with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [verifyPanelTree] at h
  | succ fuel ih =>
    intro mP hP fL L active bits hhP hmLo hmHi hL hok x hxLo hxHi hQne
    cases bits with
    | nil => simp [verifyPanelTree] at hok
    | cons isSplit rest =>
      have hmPbnd : mP.natAbs ≤ 8 * S := by
        have hSI : SI = (S : Int) := rfl
        have hmHi' : mP + hP ≤ 8 * (S : Int) := by rwa [← hSI]
        have hnat : (mP.natAbs : Int) = mP := Int.natAbs_of_nonneg (by omega)
        have hZ : (mP.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; omega
        exact Int.ofNat_le.mp hZ
      have hhLe4 : hP ≤ 4 * SI := by omega
      obtain ⟨fL', hL', hPotEq⟩ := absorbFarLoop_sound hD hT hhP hmPbnd 128 active fL L [] hL
      have hPotEq' : fL' x + nodesNegTwoPot e G getTree (absorbFarLoop getTree mP hP 128 active L []).2 x =
          fL x + nodesNegTwoPot e G getTree active x := by
        simpa using hPotEq x
      set step := absorbFarLoop getTree mP hP 128 active L []
      obtain ⟨fL'', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
        absorbPolysLoop_sound polys ws fL' step.1 [] [] hlen rfl hws (hlogAll mP hP hmPbnd hhP hhLe4)
          (fun _ h => absurd h (Nat.not_lt_zero _)) hL'
      set pstep := absorbPolysLoop mP hP polys step.1 []
      have hRMem' : ∀ p ∈ pstep.2, p ∈ polys := fun p hp => by simpa using hRMem p hp
      have hREq' : fL'' x - ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| =
          fL' x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
        simpa using hREq x
      have hgoalEq : cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
            ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| =
          cBaseR + x + fL'' x + nodesNegTwoPot e G getTree step.2 x -
            ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| := by
        linarith [hPotEq', hREq']
      rw [hgoalEq]
      have hidxMap : ∀ i < pstep.2.length, ∃ k < polys.length, polys.getD k ([], ivZero) = pstep.2.getD i ([], ivZero) := fun i hi => by
        have hmem : pstep.2[i]'hi ∈ polys := hRMem' _ (List.getElem_mem hi)
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨k, hk, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some, hkeq]
      have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
          ∀ i < pstep.2.length, (polyShift (pstep.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
        intro m h hm hh1 hh2 i hi
        obtain ⟨k, hk, hkeq⟩ := hidxMap i hi
        rw [← hkeq]; exact hlogAll m h hm hh1 hh2 k hk
      have hQneRem : ∀ i < pstep.2.length, evalHighToLow (pstep.2.getD i ([], ivZero)).1 x ≠ 0 := fun i hi => by
        obtain ⟨k, hk, hkeq⟩ := hidxMap i hi
        rw [← hkeq]; exact hQne k hk
      unfold verifyPanelTree at hok
      dsimp only at hok
      cases isSplit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact checkLeafPanel_sound hD hcBase hRLen hRWs hmPbnd (hlogRem mP hP hmPbnd hhP hhLe4) hRL hok x hxLo hxHi hQneRem
      | true =>
        simp only [↓reduceIte] at hok
        by_cases hodd : (hP % 2 != 0) = true
        · rw [hodd] at hok; simp at hok
        rw [Bool.eq_false_iff.mpr hodd] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have heven : hP % 2 = 0 := by by_contra hc; apply hodd; simp [hc]
        have h2half : 2 * (hP / 2) = hP := by omega
        have hhalfPos : 0 < hP / 2 := by omega
        have hhalfR : ((hP / 2 : Int) : ℝ) / S = ((hP : ℝ) / S) / 2 := by
          have : (2 : ℝ) * ((hP / 2 : Int) : ℝ) = (hP : ℝ) := by exact_mod_cast h2half
          rw [← this]; ring
        set rL := verifyPanelTree getTree getKnot getHeight getSlope pstep.2 cBase N fuel
          (mP - hP / 2) (hP / 2) (l2lShiftHalf pstep.1 (-1)) step.2 rest
        have hrL_ok : rL.1 = true := by by_contra hc; simp [rL, pstep, step, hc] at hok
        simp only [show rL.1 = true from hrL_ok, ↓reduceIte] at hok
        rcases le_total x ((mP : ℝ) / S) with hxL | hxR
        · have hLL := l2lShiftHalf_sound (sign := -1) (Or.inr rfl) hRL
          have hmL : ((mP - hP / 2 : Int) : ℝ) / S = (mP : ℝ) / S + ((-1 : Int) : ℝ) * (((hP : ℝ) / S) / 2) := by
            push_cast; rw [sub_div, hhalfR]; ring
          have hLL' : LocalPolyEncl fL'' (((mP - hP / 2 : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S) (l2lShiftHalf pstep.1 (-1)) := by
            rw [hmL, hhalfR]; exact hLL
          exact ih hRLen hRWs hlogRem (mP - hP / 2) (hP / 2) fL'' (l2lShiftHalf pstep.1 (-1)) step.2 rest
            hhalfPos (by omega) (by omega) hLL' hrL_ok x
            (by rw [hmL, hhalfR]; push_cast; linarith) (by rw [hmL, hhalfR]; push_cast; linarith) hQneRem
        · have hLR := l2lShiftHalf_sound (sign := 1) (Or.inl rfl) hRL
          have hmR : ((mP + hP / 2 : Int) : ℝ) / S = (mP : ℝ) / S + ((1 : Int) : ℝ) * (((hP : ℝ) / S) / 2) := by
            push_cast; rw [add_div, hhalfR]; ring
          have hLR' : LocalPolyEncl fL'' (((mP + hP / 2 : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S) (l2lShiftHalf pstep.1 1) := by
            rw [hmR, hhalfR]; exact hLR
          exact ih hRLen hRWs hlogRem (mP + hP / 2) (hP / 2) fL'' (l2lShiftHalf pstep.1 1) step.2 rL.2
            hhalfPos (by omega) (by omega) hLR' hok x
            (by rw [hmR, hhalfR]; push_cast; linarith) (by rw [hmR, hhalfR]; push_cast; linarith) hQneRem

end Trace86.Fmm

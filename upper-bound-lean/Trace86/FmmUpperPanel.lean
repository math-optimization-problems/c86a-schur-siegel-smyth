module

public import Trace86.FmmTreeWalkFastSound
public import Trace86.FmmUpperPanelCore


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm


theorem localZero9_valid (m h : ℝ) : LocalPolyEnclVar (fun _ => 0) m h localZero9 := by
  intro u _
  refine ⟨fun _ => 0, fun j hj => ?_, by simp⟩
  have hget : localZero9.getD j ivZero = ivZero := by
    have : j < 9 := hj
    interval_cases j <;> rfl
  rw [hget]; exact InIv_zero

theorem localZero15_valid (m h : ℝ) : LocalPolyEnclVar (fun _ => 0) m h localZero15 := by
  intro u _
  refine ⟨fun _ => 0, fun j hj => ?_, by simp⟩
  have hget : localZero15.getD j ivZero = ivZero := by
    have : j < 15 := hj
    interval_cases j <;> rfl
  rw [hget]; exact InIv_zero

private lemma localPolyNeg_length (L : LocalPoly) : (localPolyNeg L).length = L.length :=
  List.length_map _

private lemma localPolyNeg_getD (L : LocalPoly) (j : ℕ) :
    (localPolyNeg L).getD j ivZero = ivNeg (L.getD j ivZero) := by
  unfold localPolyNeg
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? with
  | none => rfl
  | some x => rfl

theorem localPolyNeg_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hL : LocalPolyEnclVar f m h L) :
    LocalPolyEnclVar (fun x => -f x) m h (localPolyNeg L) := by
  intro u hu
  obtain ⟨c, hc, heq⟩ := hL u hu
  refine ⟨fun j => -c j, fun j hj => ?_, ?_⟩
  · rw [localPolyNeg_length] at hj
    rw [localPolyNeg_getD]
    exact InIv_neg (hc j hj)
  · dsimp only
    rw [localPolyNeg_length, heq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma listIvAdd_length_max : ∀ (A B : List Iv),
    (listIvAdd A B).length = max A.length B.length
  | [], ys => by simp [listIvAdd]
  | xs, [] => by cases xs <;> simp [listIvAdd]
  | x :: xs, y :: ys => by
    simp only [listIvAdd, List.length_cons, listIvAdd_length_max xs ys]
    omega

private lemma listIvAdd_getD_any : ∀ (A B : List Iv) (j : ℕ),
    (listIvAdd A B).getD j ivZero = ivAdd (A.getD j ivZero) (B.getD j ivZero)
  | [], ys, j => by
    have h0 : ivAdd ivZero (ys.getD j ivZero) = ys.getD j ivZero := by
      rcases ys.getD j ivZero with ⟨a, b⟩
      exact Prod.ext (Int.zero_add a) (Int.zero_add b)
    simpa [listIvAdd] using h0.symm
  | x :: xs, [], j => by
    have h0 : ivAdd ((x :: xs).getD j ivZero) ivZero = (x :: xs).getD j ivZero := by
      rcases (x :: xs).getD j ivZero with ⟨a, b⟩
      exact Prod.ext (Int.add_zero a) (Int.add_zero b)
    simpa [listIvAdd] using h0.symm
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, j + 1 => by
    simp only [listIvAdd, List.getD_cons_succ]
    exact listIvAdd_getD_any xs ys j

theorem LocalPolyEnclVar_add {f g : ℝ → ℝ} {m h : ℝ} {A B : LocalPoly}
    (hA : LocalPolyEnclVar f m h A) (hB : LocalPolyEnclVar g m h B) :
    LocalPolyEnclVar (fun x => f x + g x) m h (listIvAdd A B) := by
  intro u hu
  obtain ⟨cA, hcA, hfeq⟩ := hA u hu
  obtain ⟨cB, hcB, hgeq⟩ := hB u hu
  let ca : ℕ → ℝ := fun j => if j < A.length then cA j else 0
  let cb : ℕ → ℝ := fun j => if j < B.length then cB j else 0
  refine ⟨fun j => ca j + cb j, fun j _ => ?_, ?_⟩
  · rw [listIvAdd_getD_any]
    refine InIv_add ?_ ?_
    · dsimp only [ca]; split_ifs with hj
      · exact hcA j hj
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact InIv_zero
    · dsimp only [cb]; split_ifs with hj
      · exact hcB j hj
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact InIv_zero
  · rw [listIvAdd_length_max]
    have hsumA : ∑ j ∈ Finset.range (max A.length B.length), ca j * u ^ j =
        ∑ j ∈ Finset.range A.length, cA j * u ^ j := by
      have hsub : Finset.range A.length ⊆ Finset.range (max A.length B.length) :=
        Finset.range_mono (le_max_left _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => by
          dsimp only [ca]; simp only [Finset.mem_range.mp hj, ↓reduceIte]
      · intro j _ hj
        have hnot : ¬ j < A.length := by simpa [Finset.mem_range] using hj
        dsimp only [ca]; simp only [hnot, ↓reduceIte, zero_mul]
    have hsumB : ∑ j ∈ Finset.range (max A.length B.length), cb j * u ^ j =
        ∑ j ∈ Finset.range B.length, cB j * u ^ j := by
      have hsub : Finset.range B.length ⊆ Finset.range (max A.length B.length) :=
        Finset.range_mono (le_max_right _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => by
          dsimp only [cb]; simp only [Finset.mem_range.mp hj, ↓reduceIte]
      · intro j _ hj
        have hnot : ¬ j < B.length := by simpa [Finset.mem_range] using hj
        dsimp only [cb]; simp only [hnot, ↓reduceIte, zero_mul]
    have hdist : ∑ j ∈ Finset.range (max A.length B.length), (ca j + cb j) * u ^ j =
        (∑ j ∈ Finset.range (max A.length B.length), ca j * u ^ j) +
        (∑ j ∈ Finset.range (max A.length B.length), cb j * u ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    dsimp only
    rw [hdist, hsumA, hsumB, hfeq, hgeq]

theorem absorbFarUpper1Int_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S)
    (minSegs fuel : ℕ) (active : List Nat) (fL : ℝ → ℝ) (L : LocalPoly)
    (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L) :
    let res := absorbFarUpper1Int getTree mP hP minSegs fuel active L
    ∃ fL' : ℝ → ℝ,
      (res.1.length = 9 ∨ res.1.length = 15) ∧
      LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
      ∀ x : ℝ, fL' x - nodesNegTwoPot e G getTree res.2 x =
        fL x - nodesNegTwoPot e G getTree active x := by
  unfold absorbFarUpper1Int
  dsimp only
  have hstep : ∀ z : LocalPoly,
      (z.length = 9 ∨ z.length = 15) →
      LocalPolyEnclVar (fun _ => 0) ((mP : ℝ) / S) ((hP : ℝ) / S) z →
      let ab := absorbFarLoop1Int getTree mP hP minSegs fuel active z []
      let res : LocalPoly × List Nat := (listIvAdd L (localPolyNeg ab.1), ab.2)
      ∃ fL' : ℝ → ℝ,
        (res.1.length = 9 ∨ res.1.length = 15) ∧
        LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x - nodesNegTwoPot e G getTree res.2 x =
          fL x - nodesNegTwoPot e G getTree active x := by
    intro z hzLen hzValid
    obtain ⟨fDel, hDelLen, hDelValid, hDelEq⟩ :=
      absorbFarLoop1Int_sound hD hT hhP hmPbnd minSegs fuel active (fun _ => 0) z [] hzLen hzValid
    refine ⟨fun x => fL x + -fDel x, ?_, LocalPolyEnclVar_add hL (localPolyNeg_sound hDelValid), fun x => ?_⟩
    · rw [listIvAdd_length_max, localPolyNeg_length]
      rcases hLlen with h1 | h1 <;> rcases hDelLen with h2 | h2 <;> simp [h1, h2]
    · have hEq := hDelEq x
      simp only [List.reverse_nil, List.nil_append] at hEq
      linarith
  exact hstep _ (by split <;> simp [localZero9, localZero15])
    (by
      split
      · exact localZero9_valid _ _
      · exact localZero15_valid _ _)

private lemma poly3Neg_sound {f : ℝ → ℝ} {m h : ℝ} {p : Poly3}
    (hf : Poly3Encl f m h p) :
    Poly3Encl (fun x => -f x) m h (poly3Neg p) := fun u hu => by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := hf u hu
  exact ⟨-c0, -c1, -c2, -c3, InIv_neg h0, InIv_neg h1, InIv_neg h2, InIv_neg h3, by
    dsimp only; rw [heq]; ring⟩

private lemma poly3Add_sound_u {f g : ℝ → ℝ} {m h : ℝ} {p q : Poly3}
    (hf : Poly3Encl f m h p) (hg : Poly3Encl g m h q) :
    Poly3Encl (fun x => f x + g x) m h (poly3Add p q) := fun u hu => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hfeq⟩ := hf u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgeq⟩ := hg u hu
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by
    dsimp only; rw [hfeq, hgeq]; ring⟩

private lemma sumAbsHi_tail_bound {L : LocalPoly} {c : ℕ → ℝ}
    (hc : ∀ j < L.length, InIv (c j) (L.getD j ivZero)) {u : ℝ} (hu : |u| ≤ 1) :
    |∑ j ∈ Finset.Ico 4 L.length, c j * u ^ j| ≤ (sumAbsHi (L.drop 4) : ℝ) / (S : ℝ) := by
  have hsum : ∀ (xs : List Iv) (k : ℕ) (g : ℕ → ℝ),
      (∀ i < xs.length, InIv (g (k + i)) (xs.getD i ivZero)) →
      |∑ i ∈ Finset.range xs.length, g (k + i) * u ^ (k + i)| ≤ (sumAbsHi xs : ℝ) / (S : ℝ) := by
    intro xs
    induction xs with
    | nil => intro k g _; simp [sumAbsHi]
    | cons x xs ih =>
      intro k g hg
      simp only [List.length_cons, Finset.sum_range_succ', sumAbsHi]
      have h0 := hg 0 (Nat.succ_pos _)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      have h0b : |g k * u ^ k| ≤ (ivAbsHi x : ℝ) / (S : ℝ) := by
        rw [abs_mul, abs_pow]
        have hu1 : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have hga : |g k| ≤ (ivAbsHi x : ℝ) / (S : ℝ) := by
          rw [le_div_iff₀ Sr_pos, mul_comm, ← abs_of_pos Sr_pos, ← abs_mul, abs_le]
          rcases h0 with ⟨h0a, h0b⟩
          have hm1 : ((-x.1 : Int) : ℝ) ≤ (ivAbsHi x : ℝ) := by
            unfold ivAbsHi
            change ((-x.1 : Int) : ℝ) ≤ ((max (-x.1) x.2 : Int) : ℝ)
            exact_mod_cast le_max_left (-x.1) x.2
          have hm2 : (x.2 : ℝ) ≤ (ivAbsHi x : ℝ) := by
            unfold ivAbsHi
            change (x.2 : ℝ) ≤ ((max (-x.1) x.2 : Int) : ℝ)
            exact_mod_cast le_max_right (-x.1) x.2
          push_cast at hm1
          exact ⟨by linarith, by linarith⟩
        exact (mul_le_of_le_one_right (abs_nonneg _) hu1).trans hga
      have hrest := ih (k + 1) g (fun i hi => by
        have := hg (i + 1) (Nat.succ_lt_succ hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      have hrew : ∑ i ∈ Finset.range xs.length, g (k + (i + 1)) * u ^ (k + (i + 1)) =
          ∑ i ∈ Finset.range xs.length, g (k + 1 + i) * u ^ (k + 1 + i) :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [hrew, Nat.add_zero]
      change |∑ i ∈ Finset.range xs.length, g (k + 1 + i) * u ^ (k + 1 + i) + g k * u ^ k| ≤
          ((ivAbsHi x + sumAbsHi xs : Int) : ℝ) / (S : ℝ)
      push_cast
      rw [add_div, add_comm (g k * u ^ k) _ |>.symm]
      exact (abs_add_le _ _).trans (add_le_add h0b hrest)
  have hrew : ∑ j ∈ Finset.Ico 4 L.length, c j * u ^ j =
      ∑ i ∈ Finset.range (L.drop 4).length, c (4 + i) * u ^ (4 + i) := by
    rw [List.length_drop]
    refine Finset.sum_bij (fun j _ => j - 4) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j1 h1 j2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro i hi; rw [Finset.mem_range] at hi; exact ⟨4 + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [show 4 + (j - 4) = j by omega]
  rw [hrew]
  refine hsum (L.drop 4) 4 c fun i hi => ?_
  rw [List.length_drop] at hi
  have hget : (L.drop 4).getD i ivZero = L.getD (4 + i) ivZero := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hget]
  exact hc (4 + i) (by omega)

private lemma LocalPolyEnclVar_toPoly3Zero {fL : ℝ → ℝ} {m h : ℝ} {Lcur : LocalPoly}
    (hL : LocalPolyEnclVar fL m h Lcur) :
    Poly3Encl fL m h
      ((Int.sub (Lcur.getD 0 ivZero).1 (sumAbsHi (Lcur.drop 4)),
        Int.add (Lcur.getD 0 ivZero).2 (sumAbsHi (Lcur.drop 4))),
       Lcur.getD 1 ivZero, Lcur.getD 2 ivZero, Lcur.getD 3 ivZero) := by
  intro u hu
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  let ca : ℕ → ℝ := fun j => if j < Lcur.length then c j else 0
  have hca : ∀ j, InIv (ca j) (Lcur.getD j ivZero) := fun j => by
    dsimp only [ca]; split_ifs with hj
    · exact hc j hj
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact InIv_zero
  set tail : ℝ := ∑ j ∈ Finset.Ico 4 Lcur.length, c j * u ^ j
  have htail : |tail| ≤ (sumAbsHi (Lcur.drop 4) : ℝ) / (S : ℝ) := sumAbsHi_tail_bound hc hu
  have htailS : (S : ℝ) * |tail| ≤ (sumAbsHi (Lcur.drop 4) : ℝ) := by
    rw [le_div_iff₀ Sr_pos] at htail; linarith
  have hsplit : ∑ j ∈ Finset.range Lcur.length, c j * u ^ j =
      ca 0 + ca 1 * u + ca 2 * u ^ 2 + ca 3 * u ^ 3 + tail := by
    by_cases h4 : 4 ≤ Lcur.length
    · have hunion : Finset.range Lcur.length = Finset.range 4 ∪ Finset.Ico 4 Lcur.length := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 Lcur.length) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hunion, Finset.sum_union hdisj]
      have hr4 : ∑ j ∈ Finset.range 4, c j * u ^ j = ca 0 + ca 1 * u + ca 2 * u ^ 2 + ca 3 * u ^ 3 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, mul_one, pow_one, ca, show 0 < Lcur.length by omega, show 1 < Lcur.length by omega,
          show 2 < Lcur.length by omega, show 3 < Lcur.length by omega, ↓reduceIte]
      rw [hr4]
    · have ht0 : tail = 0 := by
        dsimp only [tail]
        rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      rw [ht0, add_zero]
      have h1 : ∑ j ∈ Finset.range Lcur.length, c j * u ^ j =
          ∑ j ∈ Finset.range Lcur.length, ca j * u ^ j :=
        Finset.sum_congr rfl fun j hj => by
          dsimp only [ca]; simp only [Finset.mem_range.mp hj, ↓reduceIte]
      have h2 : ∑ j ∈ Finset.range Lcur.length, ca j * u ^ j =
          ∑ j ∈ Finset.range 4, ca j * u ^ j := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        have hnot : ¬ j < Lcur.length := by simpa [Finset.mem_range] using hj
        dsimp only [ca]; simp only [hnot, ↓reduceIte, zero_mul]
      rw [h1, h2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
  refine ⟨ca 0 + tail, ca 1, ca 2, ca 3, ?_, hca 1, hca 2, hca 3, ?_⟩
  · rcases hca 0 with ⟨h0a, h0b⟩
    have hSabs : -(sumAbsHi (Lcur.drop 4) : ℝ) ≤ (S : ℝ) * tail ∧ (S : ℝ) * tail ≤ (sumAbsHi (Lcur.drop 4) : ℝ) := by
      have := abs_le.mp (show |(S : ℝ) * tail| ≤ (sumAbsHi (Lcur.drop 4) : ℝ) by
        rw [abs_mul, abs_of_pos Sr_pos]; exact htailS)
      exact this
    refine ⟨?_, ?_⟩
    · change ((Lcur.getD 0 ivZero).1 - sumAbsHi (Lcur.drop 4) : Int) ≤ (S : ℝ) * (ca 0 + tail)
      push_cast; linarith [h0a, hSabs.1]
    · change (S : ℝ) * (ca 0 + tail) ≤ ((Lcur.getD 0 ivZero).2 + sumAbsHi (Lcur.drop 4) : Int)
      push_cast; linarith [h0b, hSabs.2]
  · rw [hfeq, hsplit]; ring

private lemma hkAccZero_valid_u (m : ℝ) (hPN : ℕ) : HkAccValid (fun _ => 0) m hPN hkAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hkAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private lemma hdAccZero_valid_u (m : ℝ) (hPN : ℕ) : HdAccValid (fun _ => 0) m hPN hdAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hdAccZero, hkCZero, hkEZero, hkCVal, pairVal]

theorem checkLeafUpperAccRuns1Int_sound {N : ℕ} {e G : ℕ → ℝ}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ}
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    {mP hP : Int} (hmPbnd : mP.natAbs ≤ 8 * S)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    {fL : ℝ → ℝ} {Lcur : LocalPoly} {runs : List (Nat × Nat)}
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafUpperAccRuns1Int getKS getHeight polys N mP hP Lcur runs = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < fL x - runsNegTwoPot e G runs x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  cases hP with
  | negSucc _ => simp [checkLeafUpperAccRuns1Int] at hok
  | ofNat hPN =>
    unfold checkLeafUpperAccRuns1Int at hok; dsimp only at hok
    cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
    | false => rw [hhok] at hok; cases hok
    | true =>
      rw [hhok] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hhok
      have hhPN : 0 < hPN := Nat.ble_eq.mp hhok.1
      have hhHalf : 2 * hPN ≤ S := Nat.ble_eq.mp hhok.2
      have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
      set p0Iv : Poly3 :=
        ((Int.sub (Lcur.getD 0 ivZero).1 (sumAbsHi (Lcur.drop 4)),
          Int.add (Lcur.getD 0 ivZero).2 (sumAbsHi (Lcur.drop 4))),
         Lcur.getD 1 ivZero, Lcur.getD 2 ivZero, Lcur.getD 3 ivZero)
      have hp0 : Poly3Encl fL ((mP : ℝ) / S) ((hPN : ℝ) / S) p0Iv := by
        rw [← hCastH]; exact LocalPolyEnclVar_toPoly3Zero hL
      cases hrun : evalRunsLoopFact getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) N runs hkAccZero hdAccZero with
      | mk okR pairA =>
        rcases pairA with ⟨hkA, hdA⟩
        cases okR with
        | false => rw [hrun] at hok; cases hok
        | true =>
          rw [hrun] at hok; dsimp only at hok
          set pNear := poly3Add (hdAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hdA)
            (hkAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hkA)
          set pRuns := poly3Add p0Iv (poly3Neg pNear)
          have hposMin : 0 < cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) := by
            cases hc : cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) with
            | negSucc _ => dsimp only [pRuns, pNear, p0Iv] at hc; rw [hc] at hok; cases hok
            | ofNat n =>
              dsimp only [pRuns, pNear, p0Iv] at hc; rw [hc] at hok; dsimp only [intLeFast] at hok
              have h1n : 1 ≤ n := Nat.ble_eq.mp hok
              change 0 < (n : Int); omega
          have hruns0 := evalRunsLoopFact_sound hD hKS hhPN hhHalf rfl rfl rfl hmPbnd runs
            (fun _ => 0) (fun _ => 0) hkAccZero hdAccZero
            (hkAccZero_valid_u _ _) (hdAccZero_valid_u _ _) (by rw [hrun])
          rw [hrun] at hruns0; dsimp only at hruns0
          obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := hruns0
          have hP_hd := hdAccToPoly3_sound rfl rfl rfl hHd'
          have hP_hk := hkAccToPoly3_sound rfl rfl rfl hHk'
          have hP_all : Poly3Encl (fun x => fL x - runsNegTwoPot e G runs x)
              ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
            rw [hCastH]
            convert poly3Add_sound_u hp0 (poly3Neg_sound (poly3Add_sound_u hP_hd hP_hk)) using 1
            funext x; have hx := hsum x; linarith
          have hpolys := evalPolysLoop1Int_sound (P := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0)
            polys ws _ _ hlen (fun _ h => h) hws hlog hP_all.toLowerOn
          exact cubicMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hpolys hposMin

theorem checkLeafUpperAcc1Int_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ}
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    {mP hP : Int} (hmPbnd : mP.natAbs ≤ 8 * S)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    {fL : ℝ → ℝ} {Lcur : LocalPoly} {stillNear : List Nat}
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafUpperAcc1Int getTree getKS getHeight polys N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < fL x - nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  unfold checkLeafUpperAcc1Int at hok
  rw [mergeNodeRunsNat_eq] at hok
  cases hmr : mergeNodeRuns getTree stillNear with
  | mk okM runs =>
    cases okM with
    | false => rw [hmr] at hok; cases hok
    | true =>
      rw [hmr] at hok; dsimp only at hok
      intro x hx1 hx2 hnz
      have hres := checkLeafUpperAccRuns1Int_sound hD hKS hlen hws hmPbnd hlog hL hok x hx1 hx2 hnz
      have hmrs := mergeNodeRuns_sound e G getTree stillNear (by rw [hmr]) x
      rw [hmr] at hmrs; dsimp only at hmrs; rwa [← hmrs]

theorem verifyUpperPanelTreeFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ}
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlogAll : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    ∀ (fuel : ℕ) (mP hP : Int) (fL : ℝ → ℝ) (L : LocalPoly) (active : List Nat) (cmds : List Nat),
      0 < hP → 0 ≤ mP - hP → mP + hP ≤ 8 * SI →
      (L.length = 9 ∨ L.length = 15) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      (verifyUpperPanelTreeFast getTree getKS getHeight polys N fuel mP hP L active cmds).1 = true →
      ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
        (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
        0 < fL x - nodesNegTwoPot e G getTree active x -
          ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  intro fuel
  induction fuel generalizing polys ws with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [verifyUpperPanelTreeFast] at h
  | succ fuel ih =>
    intro mP hP fL L active cmds hhP hmLo hmHi hLlen hL hok x hxLo hxHi hQne
    cases cmds with
    | nil => simp [verifyUpperPanelTreeFast] at hok
    | cons cmd rest =>
      have hmPbnd : mP.natAbs ≤ 8 * S := by
        have hSI : SI = (S : Int) := rfl
        have hmHi' : mP + hP ≤ 8 * (S : Int) := by rwa [← hSI]
        have hnat : (mP.natAbs : Int) = mP := Int.natAbs_of_nonneg (by omega)
        have hZ : (mP.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; omega
        exact Int.ofNat_le.mp hZ
      have hhLe4 : hP ≤ 4 * SI := by omega
      cases hcmd0 : Nat.beq cmd 0 with
      | true =>
        unfold verifyUpperPanelTreeFast at hok; dsimp only at hok; rw [hcmd0] at hok; dsimp only at hok
        exact checkLeafUpperAcc1Int_sound hD hKS hlen hws hmPbnd (hlogAll mP hP hmPbnd hhP hhLe4) hL hok x hxLo hxHi hQne
      | false =>
        set isSplit := Nat.mod cmd 2
        set q1 := Nat.div cmd 2
        set farMode := Nat.mod q1 8
        set mask := Nat.div q1 8
        set step := match Nat.beq farMode 0 with
          | true => (L, active)
          | false => absorbFarUpper1Int getTree mP hP (farModeToMinSegs farMode) 128 active L
        have hstep : ∃ fL' : ℝ → ℝ,
            (step.1.length = 9 ∨ step.1.length = 15) ∧
            LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) step.1 ∧
            fL' x - nodesNegTwoPot e G getTree step.2 x = fL x - nodesNegTwoPot e G getTree active x := by
          dsimp only [step]
          cases hfm : Nat.beq farMode 0 with
          | true => exact ⟨fL, hLlen, hL, rfl⟩
          | false =>
            obtain ⟨fL', hLen', hL', hPotEq⟩ := absorbFarUpper1Int_sound hD hT hhP hmPbnd (farModeToMinSegs farMode) 128 active fL L hLlen hL
            exact ⟨fL', hLen', hL', hPotEq x⟩
        obtain ⟨fL', hLen1, hL', hPotEq'⟩ := hstep
        set pstep := match Nat.beq mask 0 with | true => (step.1, polys) | false => absorbPolysMasked1Int mP hP polys mask step.1 []
        have hpstep : ∃ (fL'' : ℝ → ℝ) (remWs : List ℝ),
            pstep.2.length = remWs.length ∧
            (∀ i < pstep.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (pstep.2.getD i ([], ivZero)).2) ∧
            (∀ p ∈ pstep.2, p ∈ polys) ∧
            (pstep.1.length = 9 ∨ pstep.1.length = 15) ∧
            LocalPolyEnclVar fL'' ((mP : ℝ) / S) ((hP : ℝ) / S) pstep.1 ∧
            fL'' x - ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| =
              fL' x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
          dsimp only [pstep]
          cases hmz : Nat.beq mask 0 with
          | true => exact ⟨fL', ws, hlen, hws, fun _ hp => hp, hLen1, hL', rfl⟩
          | false =>
            obtain ⟨fL'', remWs, hRLen, hRWs, hRMem, hLen2, hRL, hREq⟩ :=
              absorbPolysMasked1IntVar_sound polys mask ws fL' step.1 hlen hws (hlogAll mP hP hmPbnd hhP hhLe4) hLen1 hL'
            exact ⟨fL'', remWs, hRLen, hRWs, hRMem, hLen2, hRL, hREq x⟩
        obtain ⟨fL'', remWs, hRLen, hRWs, hRMem', hRLlen, hRL, hREq'⟩ := hpstep
        have hgoalEq : fL x - nodesNegTwoPot e G getTree active x -
              ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| =
            fL'' x - nodesNegTwoPot e G getTree step.2 x -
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
          intro m h hm hh1 hh2 i hi; obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hlogAll m h hm hh1 hh2 k hk
        have hQneRem : ∀ i < pstep.2.length, evalHighToLow (pstep.2.getD i ([], ivZero)).1 x ≠ 0 := fun i hi => by
          obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hQne k hk
        have hok' : (match Nat.beq isSplit 1 with
            | true =>
              if hP % 2 != 0 then (false, []) else
              let hHalf := hP / 2
              let Ls := shrinkLocalTo9 pstep.1
              match rest with
              | 0 :: 0 :: restTail =>
                match mergeNodeRunsNat getTree step.2 with
                | (false, _) => (false, [])
                | (true, runs) =>
                  let lr := l2lDeg3Both9 Ls
                  match checkLeafUpperAccRuns1Int getKS getHeight pstep.2 N (Int.sub mP hHalf) hHalf lr.1 runs with
                  | false => (false, [])
                  | true =>
                    (checkLeafUpperAccRuns1Int getKS getHeight pstep.2 N (Int.add mP hHalf) hHalf lr.2 runs, restTail)
              | _ =>
                let lr := l2lDeg8Both9 Ls
                match verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                    (Int.sub mP hHalf) hHalf lr.1 step.2 rest with
                | (false, _) => (false, [])
                | (true, rest2) =>
                  verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                    (Int.add mP hHalf) hHalf lr.2 step.2 rest2
            | false => (checkLeafUpperAcc1Int getTree getKS getHeight pstep.2 N mP hP pstep.1 step.2, rest)).1 = true := by
          unfold verifyUpperPanelTreeFast at hok; dsimp only at hok; rw [hcmd0] at hok; dsimp only at hok; exact hok
        cases hsp : Nat.beq isSplit 1 with
        | false =>
          rw [hsp] at hok'; dsimp only at hok'
          exact checkLeafUpperAcc1Int_sound hD hKS hRLen hRWs hmPbnd (hlogRem mP hP hmPbnd hhP hhLe4) hRL hok' x hxLo hxHi hQneRem
        | true =>
          rw [hsp] at hok'; dsimp only at hok'
          by_cases hodd : (hP % 2 != 0) = true
          · rw [hodd] at hok'; simp at hok'
          rw [Bool.eq_false_iff.mpr hodd] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
          have heven : hP % 2 = 0 := by by_contra hc; apply hodd; simp [hc]
          have h2half : 2 * (hP / 2) = hP := by omega
          have hhalfPos : 0 < hP / 2 := by omega
          have hhalfLe4 : hP / 2 ≤ 4 * SI := by omega
          have hhalfR : ((hP / 2 : Int) : ℝ) / S = ((hP : ℝ) / S) / 2 := by
            have : (2 : ℝ) * ((hP / 2 : Int) : ℝ) = (hP : ℝ) := by exact_mod_cast h2half
            rw [← this]; ring
          obtain ⟨hLsLen0, hLs⟩ := shrinkLocalTo9_sound hRL
          have hLsLen : (shrinkLocalTo9 pstep.1).length = 9 ∨ (shrinkLocalTo9 pstep.1).length = 15 := hLsLen0 hRLlen
          have hmL_eq : ((Int.sub mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + (-1 : ℝ) * (((hP : ℝ) / S) / 2) := by
            change ((mP - hP / 2 : Int) : ℝ) / S = _; push_cast; rw [sub_div, hhalfR]; ring
          have hmR_eq : ((Int.add mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + (1 : ℝ) * (((hP : ℝ) / S) / 2) := by
            change ((mP + hP / 2 : Int) : ℝ) / S = _; push_cast; rw [add_div, hhalfR]; ring
          by_cases h00 : ∃ rt, rest = 0 :: 0 :: rt
          · obtain ⟨rt, rfl⟩ := h00
            rw [mergeNodeRunsNat_eq] at hok'
            cases hmr : mergeNodeRuns getTree step.2 with
            | mk okM runs =>
              cases okM with
              | false => rw [hmr] at hok'; simp at hok'
              | true =>
                rw [hmr] at hok'; dsimp only at hok'
                cases hchkL : checkLeafUpperAccRuns1Int getKS getHeight pstep.2 N
                    (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).1 runs with
                | false => rw [hchkL] at hok'; simp at hok'
                | true =>
                  rw [hchkL] at hok'; dsimp only at hok'
                  obtain ⟨hLL, hLR⟩ := l2lDeg3Both9_sound hLsLen hLs
                  have hmrs := mergeNodeRuns_sound e G getTree step.2 (by rw [hmr]) x
                  rw [hmr] at hmrs; dsimp only at hmrs
                  rw [← hmrs]
                  rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                  · have hmLbnd : (Int.sub mP (hP / 2)).natAbs ≤ 8 * S := by
                      have hSI : SI = (S : Int) := rfl
                      have hnat : ((Int.sub mP (hP / 2)).natAbs : Int) = mP - hP / 2 := Int.natAbs_of_nonneg (by change 0 ≤ mP - hP / 2; omega)
                      have hZ : ((Int.sub mP (hP / 2)).natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
                        rw [hnat]; push_cast; rw [← hSI]; omega
                      exact Int.ofNat_le.mp hZ
                    have hLL' : LocalPolyEnclVar fL'' (((Int.sub mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                        (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).1 := by rw [hmL_eq, hhalfR]; exact hLL
                    exact checkLeafUpperAccRuns1Int_sound hD hKS hRLen hRWs hmLbnd
                      (hlogRem (Int.sub mP (hP / 2)) (hP / 2) hmLbnd hhalfPos hhalfLe4) hLL' hchkL x
                      (by rw [hmL_eq, hhalfR]; linarith) (by rw [hmL_eq, hhalfR]; linarith) hQneRem
                  · have hmRbnd : (Int.add mP (hP / 2)).natAbs ≤ 8 * S := by
                      have hSI : SI = (S : Int) := rfl
                      have hnat : ((Int.add mP (hP / 2)).natAbs : Int) = mP + hP / 2 := Int.natAbs_of_nonneg (by change 0 ≤ mP + hP / 2; omega)
                      have hZ : ((Int.add mP (hP / 2)).natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
                        rw [hnat]; push_cast; rw [← hSI]; omega
                      exact Int.ofNat_le.mp hZ
                    have hLR' : LocalPolyEnclVar fL'' (((Int.add mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                        (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).2 := by rw [hmR_eq, hhalfR]; exact hLR
                    exact checkLeafUpperAccRuns1Int_sound hD hKS hRLen hRWs hmRbnd
                      (hlogRem (Int.add mP (hP / 2)) (hP / 2) hmRbnd hhalfPos hhalfLe4) hLR' hok' x
                      (by rw [hmR_eq, hhalfR]; linarith) (by rw [hmR_eq, hhalfR]; linarith) hQneRem
          · have hok_nz : (match verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest with
                | (false, _) => (false, [])
                | (true, rest2) =>
                  verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                    (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 step.2 rest2).1 = true := by
              cases rest with
              | nil => exact hok'
              | cons c1 rt1 =>
                cases c1 with
                | succ _ => exact hok'
                | zero =>
                  cases rt1 with
                  | nil => exact hok'
                  | cons c2 rt2 =>
                    cases c2 with
                    | succ _ => exact hok'
                    | zero => exact absurd ⟨rt2, rfl⟩ h00
            obtain ⟨hLenL, hLenR, hLL, hLR⟩ := l2lDeg8Both9_sound hLsLen hLs
            cases hrL : verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest with
            | mk okL rest2 =>
              cases okL with
              | false => rw [hrL] at hok_nz; simp at hok_nz
              | true =>
                rw [hrL] at hok_nz; dsimp only at hok_nz
                have hrL1 : (verifyUpperPanelTreeFast getTree getKS getHeight pstep.2 N fuel
                    (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest).1 = true := by rw [hrL]
                rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                · have hLL' : LocalPolyEnclVar fL'' (((Int.sub mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                      (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 := by rw [hmL_eq, hhalfR]; exact hLL
                  exact ih hRLen hRWs hlogRem (Int.sub mP (hP / 2)) (hP / 2) fL''
                    (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest
                    hhalfPos (by change 0 ≤ mP - hP / 2 - hP / 2; omega) (by change mP - hP / 2 + hP / 2 ≤ 8 * SI; omega)
                    hLenL hLL' hrL1 x (by rw [hmL_eq, hhalfR]; linarith) (by rw [hmL_eq, hhalfR]; linarith) hQneRem
                · have hLR' : LocalPolyEnclVar fL'' (((Int.add mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                      (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 := by rw [hmR_eq, hhalfR]; exact hLR
                  exact ih hRLen hRWs hlogRem (Int.add mP (hP / 2)) (hP / 2) fL''
                    (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 step.2 rest2
                    hhalfPos (by change 0 ≤ mP + hP / 2 - hP / 2; omega) (by change mP + hP / 2 + hP / 2 ≤ 8 * SI; omega)
                    hLenR hLR' hok_nz x (by rw [hmR_eq, hhalfR]; linarith) (by rw [hmR_eq, hhalfR]; linarith) hQneRem

theorem stepUpperPanelDir_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {st : UpperPanelState} {fL : ℝ → ℝ} {ws : List ℝ} (goRight : Bool)
    (hhP : 0 < st.2.1) (heven : st.2.1 % 2 = 0)
    (hmLo : 0 ≤ st.1 - st.2.1) (hmHi : st.1 + st.2.1 ≤ 8 * SI)
    (hlen : st.2.2.2.2.length = ws.length)
    (hws : ∀ i < st.2.2.2.2.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (st.2.2.2.2.getD i ([], ivZero)).2)
    (hlog : ∀ i < st.2.2.2.2.length, (polyShift (st.2.2.2.2.getD i ([], ivZero)).1 st.1 st.2.1).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hLlen : st.2.2.1.length = 9 ∨ st.2.2.1.length = 15)
    (hL : LocalPolyEnclVar fL ((st.1 : ℝ) / S) ((st.2.1 : ℝ) / S) st.2.2.1) :
    let st' := stepUpperPanelDir getTree st goRight
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      0 < st'.2.1 ∧ 0 ≤ st'.1 - st'.2.1 ∧ st'.1 + st'.2.1 ≤ 8 * SI ∧
      st'.2.1 = st.2.1 / 2 ∧
      st'.2.2.2.2.length = remWs.length ∧
      (∀ i < st'.2.2.2.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (st'.2.2.2.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ st'.2.2.2.2, p ∈ st.2.2.2.2) ∧
      (st'.2.2.1.length = 9 ∨ st'.2.2.1.length = 15) ∧
      LocalPolyEnclVar fL' ((st'.1 : ℝ) / S) ((st'.2.1 : ℝ) / S) st'.2.2.1 ∧
      ∀ x : ℝ, fL' x - nodesNegTwoPot e G getTree st'.2.2.2.1 x -
          ∑ i ∈ Finset.range st'.2.2.2.2.length, remWs.getD i 0 * Real.log |evalHighToLow (st'.2.2.2.2.getD i ([], ivZero)).1 x| =
        fL x - nodesNegTwoPot e G getTree st.2.2.2.1 x -
          ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := by
  have hmPbnd : st.1.natAbs ≤ 8 * S := by
    have hSI : SI = (S : Int) := rfl
    have hnat : (st.1.natAbs : Int) = st.1 := Int.natAbs_of_nonneg (by omega)
    have hZ : (st.1.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; rw [← hSI]; omega
    exact Int.ofNat_le.mp hZ
  obtain ⟨fL1, hLen1, hL1, hEq1⟩ := absorbFarUpper1Int_sound hD hT hhP hmPbnd 1 128 st.2.2.2.1 fL st.2.2.1 hLlen hL
  set ab := absorbFarUpper1Int getTree st.1 st.2.1 1 128 st.2.2.2.1 st.2.2.1
  set pb := match st.2.2.2.2 with
    | [] => (ab.1, [])
    | _ => absorbPolysMasked1Int st.1 st.2.1 st.2.2.2.2 (Nat.sub (Nat.pow 2 st.2.2.2.2.length) 1) ab.1 []
  have hpb : ∃ (fL2 : ℝ → ℝ) (remWs : List ℝ),
      pb.2.length = remWs.length ∧
      (∀ i < pb.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (pb.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ pb.2, p ∈ st.2.2.2.2) ∧
      (pb.1.length = 9 ∨ pb.1.length = 15) ∧
      LocalPolyEnclVar fL2 ((st.1 : ℝ) / S) ((st.2.1 : ℝ) / S) pb.1 ∧
      ∀ x : ℝ, fL2 x - ∑ i ∈ Finset.range pb.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pb.2.getD i ([], ivZero)).1 x| =
        fL1 x - ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := by
    by_cases hp : st.2.2.2.2 = []
    · have hpbEq : pb = (ab.1, []) := by dsimp only [pb]; rw [hp]
      rw [hp] at hlen
      rw [hpbEq, hp]
      exact ⟨fL1, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => h, hLen1, hL1, fun _ => by simp⟩
    · have hpbEq : pb = absorbPolysMasked1Int st.1 st.2.1 st.2.2.2.2 (Nat.sub (Nat.pow 2 st.2.2.2.2.length) 1) ab.1 [] := by
        dsimp only [pb]; cases h : st.2.2.2.2 with | nil => exact absurd h hp | cons _ _ => rfl
      rw [hpbEq]
      exact absorbPolysMasked1IntVar_sound st.2.2.2.2 (Nat.sub (Nat.pow 2 st.2.2.2.2.length) 1) ws fL1 ab.1 hlen hws hlog hLen1 hL1
  obtain ⟨fL2, remWs, hRLen, hRWs, hRMem, hLen2, hL2, hEq2⟩ := hpb
  obtain ⟨hLsLen0, hLs⟩ := shrinkLocalTo9_sound hL2
  have hLsLen : (shrinkLocalTo9 pb.1).length = 9 ∨ (shrinkLocalTo9 pb.1).length = 15 := hLsLen0 hLen2
  obtain ⟨hLenL, hLenR, hLL, hLR⟩ := l2lDeg8Both9_sound hLsLen hLs
  have h2h : 2 * (st.2.1 / 2) = st.2.1 := by omega
  have hhalfR : ((st.2.1 / 2 : Int) : ℝ) / S = ((st.2.1 : ℝ) / S) / 2 := by
    have : (2 : ℝ) * ((st.2.1 / 2 : Int) : ℝ) = (st.2.1 : ℝ) := by exact_mod_cast h2h
    field_simp [Sr_pos.ne']; linarith
  have hComb : ∀ x : ℝ, fL2 x - nodesNegTwoPot e G getTree ab.2 x -
      ∑ i ∈ Finset.range pb.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pb.2.getD i ([], ivZero)).1 x| =
      fL x - nodesNegTwoPot e G getTree st.2.2.2.1 x -
      ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x| := fun x => by
    linarith [hEq1 x, hEq2 x]
  dsimp only [stepUpperPanelDir]
  cases goRight with
  | false =>
    dsimp only
    refine ⟨fL2, remWs, by omega, by change 0 ≤ st.1 - st.2.1 / 2 - st.2.1 / 2; omega,
      by change st.1 - st.2.1 / 2 + st.2.1 / 2 ≤ 8 * SI; omega, rfl, hRLen, hRWs, hRMem, hLenL, ?_, hComb⟩
    have hmL : ((Int.sub st.1 (st.2.1 / 2) : Int) : ℝ) / S = (st.1 : ℝ) / S + (-1 : ℝ) * (((st.2.1 : ℝ) / S) / 2) := by
      change ((st.1 - st.2.1 / 2 : Int) : ℝ) / S = _; push_cast; rw [sub_div, hhalfR]; ring
    rw [hmL, hhalfR]; exact hLL
  | true =>
    dsimp only
    refine ⟨fL2, remWs, by omega, by change 0 ≤ st.1 + st.2.1 / 2 - st.2.1 / 2; omega,
      by change st.1 + st.2.1 / 2 + st.2.1 / 2 ≤ 8 * SI; omega, rfl, hRLen, hRWs, hRMem, hLenR, ?_, hComb⟩
    have hmR : ((Int.add st.1 (st.2.1 / 2) : Int) : ℝ) / S = (st.1 : ℝ) / S + (1 : ℝ) * (((st.2.1 : ℝ) / S) / 2) := by
      change ((st.1 + st.2.1 / 2 : Int) : ℝ) / S = _; push_cast; rw [add_div, hhalfR]; ring
    rw [hmR, hhalfR]; exact hLR

theorem followUpperPanelPath_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree) :
    ∀ (path : List Bool) (st : UpperPanelState) (fL : ℝ → ℝ) (ws : List ℝ),
      0 < st.2.1 → st.2.1 % ((2 ^ path.length : Nat) : Int) = 0 →
      0 ≤ st.1 - st.2.1 → st.1 + st.2.1 ≤ 8 * SI →
      st.2.2.2.2.length = ws.length →
      (∀ i < st.2.2.2.2.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (st.2.2.2.2.getD i ([], ivZero)).2) →
      (∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
        ∀ i < st.2.2.2.2.length, (polyShift (st.2.2.2.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      (st.2.2.1.length = 9 ∨ st.2.2.1.length = 15) →
      LocalPolyEnclVar fL ((st.1 : ℝ) / S) ((st.2.1 : ℝ) / S) st.2.2.1 →
      let st' := followUpperPanelPath getTree st path
      ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
        0 < st'.2.1 ∧ 0 ≤ st'.1 - st'.2.1 ∧ st'.1 + st'.2.1 ≤ 8 * SI ∧
        st'.2.2.2.2.length = remWs.length ∧
        (∀ i < st'.2.2.2.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (st'.2.2.2.2.getD i ([], ivZero)).2) ∧
        (∀ p ∈ st'.2.2.2.2, p ∈ st.2.2.2.2) ∧
        (st'.2.2.1.length = 9 ∨ st'.2.2.1.length = 15) ∧
        LocalPolyEnclVar fL' ((st'.1 : ℝ) / S) ((st'.2.1 : ℝ) / S) st'.2.2.1 ∧
        ∀ x : ℝ, fL' x - nodesNegTwoPot e G getTree st'.2.2.2.1 x -
            ∑ i ∈ Finset.range st'.2.2.2.2.length, remWs.getD i 0 * Real.log |evalHighToLow (st'.2.2.2.2.getD i ([], ivZero)).1 x| =
          fL x - nodesNegTwoPot e G getTree st.2.2.2.1 x -
            ∑ i ∈ Finset.range st.2.2.2.2.length, ws.getD i 0 * Real.log |evalHighToLow (st.2.2.2.2.getD i ([], ivZero)).1 x|
  | [], st, fL, ws, hhP, _, hmLo, hmHi, hlen, hws, _, hLlen, hL =>
    ⟨fL, ws, hhP, hmLo, hmHi, hlen, hws, fun _ hp => hp, hLlen, hL, fun _ => rfl⟩
  | dir :: rest, st, fL, ws, hhP, hdiv, hmLo, hmHi, hlen, hws, hlogAll, hLlen, hL => by
    have hpow : (2 ^ (dir :: rest).length : Nat) = 2 * 2 ^ rest.length := by
      simp [List.length_cons, pow_succ, Nat.mul_comm]
    have hdiv2 : st.2.1 % 2 = 0 := by
      have h1 : (2 : Int) ∣ ((2 ^ (dir :: rest).length : Nat) : Int) := by
        rw [hpow]; push_cast; exact dvd_mul_right _ _
      exact Int.emod_eq_zero_of_dvd (h1.trans (Int.dvd_of_emod_eq_zero hdiv))
    have hmPbnd : st.1.natAbs ≤ 8 * S := by
      have hSI : SI = (S : Int) := rfl
      have hnat : (st.1.natAbs : Int) = st.1 := Int.natAbs_of_nonneg (by omega)
      have hZ : (st.1.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; rw [← hSI]; omega
      exact Int.ofNat_le.mp hZ
    have hhLe4 : st.2.1 ≤ 4 * SI := by omega
    obtain ⟨fL1, ws1, hh1, hmLo1, hmHi1, hdivEq, hlen1, hws1, hmem1, hLlen1, hL1, hEq1⟩ :=
      stepUpperPanelDir_sound hD hT dir hhP hdiv2 hmLo hmHi hlen hws (hlogAll st.1 st.2.1 hmPbnd hhP hhLe4) hLlen hL
    have hdiv' : (stepUpperPanelDir getTree st dir).2.1 % ((2 ^ rest.length : Nat) : Int) = 0 := by
      rw [hdivEq]
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
      rw [hpow] at hq; push_cast at hq
      have hq' : st.2.1 / 2 = ((2 ^ rest.length : Nat) : Int) * q := by
        have : st.2.1 = 2 * (((2 ^ rest.length : Nat) : Int) * q) := by
          push_cast; rw [hq]; ring
        omega
      exact Int.emod_eq_zero_of_dvd ⟨q, hq'⟩
    have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
        ∀ i < (stepUpperPanelDir getTree st dir).2.2.2.2.length,
          (polyShift ((stepUpperPanelDir getTree st dir).2.2.2.2.getD i ([], ivZero)).1 m h).foldl
            (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
      intro m h hm hh1' hh2' i hi
      have hmem : (stepUpperPanelDir getTree st dir).2.2.2.2[i]'hi ∈ st.2.2.2.2 := hmem1 _ (List.getElem_mem hi)
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hget : st.2.2.2.2.getD k ([], ivZero) = (stepUpperPanelDir getTree st dir).2.2.2.2.getD i ([], ivZero) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some, hkeq]
      rw [← hget]; exact hlogAll m h hm hh1' hh2' k hk
    obtain ⟨fL2, ws2, hh2, hmLo2, hmHi2, hlen2, hws2, hmem2, hLlen2, hL2, hEq2⟩ :=
      followUpperPanelPath_sound hD hT rest (stepUpperPanelDir getTree st dir) fL1 ws1
        hh1 hdiv' hmLo1 hmHi1 hlen1 hws1 hlogRem hLlen1 hL1
    exact ⟨fL2, ws2, hh2, hmLo2, hmHi2, hlen2, hws2, fun p hp => hmem1 p (hmem2 p hp), hLlen2, hL2,
      fun x => (hEq2 x).trans (hEq1 x)⟩

end Trace86.Fmm

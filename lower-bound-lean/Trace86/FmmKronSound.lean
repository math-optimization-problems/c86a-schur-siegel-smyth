module

public import Trace86.FmmKron
public import Trace86.FmmArithSound
import Trace86.FmmAnalytic2

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

theorem packBase_eq (B : ℕ) : ∀ xs : List ℕ,
    packBase B xs = ∑ i ∈ Finset.range xs.length, xs.getD i 0 * B ^ i
  | [] => by simp [packBase]
  | a :: as => by
    rw [packBase, packBase_eq B as, List.length_cons, Finset.sum_range_succ']
    change a + B * (∑ i ∈ Finset.range as.length, as.getD i 0 * B ^ i) = _
    rw [Finset.mul_sum, add_comm]
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem unpackBase_len (B : ℕ) : ∀ (m x : ℕ), (unpackBase B m x).length = m
  | 0, _ => rfl
  | m + 1, x => by simp [unpackBase, unpackBase_len B m]

theorem unpackBase_getD (B : ℕ) : ∀ (m x k : ℕ), k < m →
    (unpackBase B m x).getD k 0 = (x / B ^ k) % B
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, x, 0, _ => by simp only [unpackBase, List.getD_cons_zero, pow_zero, Nat.div_one]; rfl
  | m + 1, x, k + 1, hk => by
    simp only [unpackBase, List.getD_cons_succ]
    rw [unpackBase_getD B m (Nat.div x B) k (Nat.lt_of_succ_lt_succ hk)]
    change ((x / B) / B ^ k) % B = (x / B ^ (k + 1)) % B
    rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem radix_low_lt {B : ℕ} (hB : 0 < B) {c : ℕ → ℕ} :
    ∀ k : ℕ, (∀ m < k, c m < B) → ∑ m ∈ Finset.range k, c m * B ^ m < B ^ k
  | 0, _ => by simp
  | k + 1, hc => by
    rw [Finset.sum_range_succ]
    have ih := radix_low_lt hB k (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    have hck : c k ≤ B - 1 := Nat.le_sub_one_of_lt (hc k (Nat.lt_succ_self k))
    have hmul : c k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ hck
    have hpow : (B - 1) * B ^ k + B ^ k = B ^ (k + 1) := by
      rw [pow_succ, ← Nat.add_one_mul, Nat.sub_add_cancel hB, Nat.mul_comm]
    omega

theorem radix_extract {B : ℕ} (hB : 0 < B) {N : ℕ} {c : ℕ → ℕ}
    (hc : ∀ m < N, c m < B) {k : ℕ} (hk : k < N) :
    (∑ m ∈ Finset.range N, c m * B ^ m) / B ^ k % B = c k := by
  have hN : k + (N - k) = N := by omega
  have hNk : 1 ≤ N - k := by omega
  have hsplit : ∑ m ∈ Finset.range N, c m * B ^ m =
      (∑ m ∈ Finset.range k, c m * B ^ m) +
        (c k + B * ∑ j ∈ Finset.range (N - k - 1), c (k + 1 + j) * B ^ j) * B ^ k := by
    rw [← hN, Finset.sum_range_add]
    congr 1
    rw [show N - k = (N - k - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
    simp only [Nat.add_zero, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr (by congr 1; omega) fun j _ => ?_
    rw [show k + (j + 1) = k + 1 + j by omega, pow_add, pow_add, pow_one]
    ring
  rw [hsplit]
  have hBk : 0 < B ^ k := Nat.pow_pos hB
  rw [Nat.add_mul_div_right _ _ hBk]
  have hlow : (∑ m ∈ Finset.range k, c m * B ^ m) / B ^ k = 0 :=
    Nat.div_eq_of_lt (radix_low_lt hB k (fun m hm => hc m (lt_trans hm hk)))
  rw [hlow, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k hk)]

def natConvCoeff (as bs : List ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range bs.length,
    if i + j = k then as.getD i 0 * bs.getD j 0 else 0

theorem packBase_mul_eq (B : ℕ) (as bs : List ℕ) :
    packBase B as * packBase B bs =
      ∑ k ∈ Finset.range (as.length + bs.length), natConvCoeff as bs k * B ^ k := by
  rw [packBase_eq B as, packBase_eq B bs, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range as.length, ∀ j ∈ Finset.range bs.length,
      as.getD i 0 * B ^ i * (bs.getD j 0 * B ^ j) =
        ∑ k ∈ Finset.range (as.length + bs.length),
          (if i + j = k then as.getD i 0 * bs.getD j 0 else 0) * B ^ k := by
    intro i hi j hj
    have hij : i + j ∈ Finset.range (as.length + bs.length) := by
      rw [Finset.mem_range] at hi hj ⊢; omega
    rw [Finset.sum_eq_single (i + j)]
    · simp only [↓reduceIte, pow_add]; ring
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hij hnot
  calc ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range bs.length, as.getD i 0 * B ^ i * (bs.getD j 0 * B ^ j)
      = ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range bs.length,
          ∑ k ∈ Finset.range (as.length + bs.length),
            (if i + j = k then as.getD i 0 * bs.getD j 0 else 0) * B ^ k :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    _ = ∑ k ∈ Finset.range (as.length + bs.length), natConvCoeff as bs k * B ^ k := by
        simp_rw [natConvCoeff, Finset.sum_mul]
        trans ∑ i ∈ Finset.range as.length, ∑ k ∈ Finset.range (as.length + bs.length),
            ∑ j ∈ Finset.range bs.length,
              (if i + j = k then as.getD i 0 * bs.getD j 0 else 0) * B ^ k
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · exact Finset.sum_comm

theorem natConvCoeff_prefix {as bs : List ℕ} {n k : ℕ}
    (ha : as.length = n) (hb : bs.length = n) (hk : k < n) :
    natConvCoeff as bs k = ∑ i ∈ Finset.range (k + 1), as.getD i 0 * bs.getD (k - i) 0 := by
  unfold natConvCoeff
  rw [ha, hb]
  have hinner : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) =
        if i ≤ k then as.getD i 0 * bs.getD (k - i) 0 else 0 := by
    intro i _
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [ite_eq_right hik]; apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.range (k + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  · intro i _ hnot; rw [ite_eq_right (by rw [Finset.mem_range] at hnot; omega)]

theorem natConvCoeff_suffix {as bs : List ℕ} {n k : ℕ}
    (ha : as.length = n) (hb : bs.length = n) (hk1 : n ≤ k) (_hk2 : k < 2 * n) :
    natConvCoeff as bs k = ∑ i ∈ Finset.Ico (k + 1 - n) n, as.getD i 0 * bs.getD (k - i) 0 := by
  unfold natConvCoeff
  rw [ha, hb]
  have hinner : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) =
        if k + 1 - n ≤ i then as.getD i 0 * bs.getD (k - i) 0 else 0 := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    by_cases hik : k + 1 - n ≤ i
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [ite_eq_right hik]; apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.Ico (k + 1 - n) n ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_Ico.mp hi).1]
  · intro i hi hnot
    have hin : i < n := Finset.mem_range.mp hi
    rw [ite_eq_right (by intro hle; exact hnot (Finset.mem_Ico.mpr ⟨hle, hin⟩))]

theorem unpackBase_mul_getD {B m : ℕ} (hB : 0 < B) {as bs : List ℕ}
    (hbnd : ∀ k < as.length + bs.length, natConvCoeff as bs k < B)
    {k : ℕ} (hkm : k < m) (hkn : k < as.length + bs.length) :
    (unpackBase B m (Nat.mul (packBase B as) (packBase B bs))).getD k 0 = natConvCoeff as bs k := by
  rw [unpackBase_getD B m _ k hkm]
  change (packBase B as * packBase B bs) / B ^ k % B = natConvCoeff as bs k
  rw [packBase_mul_eq B as bs]
  exact radix_extract hB hbnd hkn

theorem packBiasedChk_spec (B M2 : ℕ) (MI : ℤ) : ∀ xs : List ℤ,
    (packBiasedChk B M2 MI xs).1 = true →
    (∀ i < xs.length, 0 ≤ xs.getD i 0 + MI ∧ (xs.getD i 0 + MI).toNat ≤ M2) ∧
    (packBiasedChk B M2 MI xs).2 = packBase B (xs.map fun x => (x + MI).toNat)
  | [], _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | x :: xs, hok => by
    revert hok
    unfold packBiasedChk
    cases hr : packBiasedChk B M2 MI xs with
    | mk ok acc =>
      cases ok with
      | false => intro hok; simp at hok
      | true =>
        obtain ⟨hxs, hpk⟩ := packBiasedChk_spec B M2 MI xs (by rw [hr])
        rw [hr] at hpk; dsimp only at hpk
        cases hadd : Int.add x MI with
        | negSucc _ => intro hok; simp at hok
        | ofNat v =>
          dsimp only
          cases hle : Nat.ble v M2 with
          | false => intro hok; simp at hok
          | true =>
            intro _
            simp only [↓reduceIte]
            have hv : v ≤ M2 := Nat.le_of_ble_eq_true hle
            have hadd' : x + MI = (v : ℤ) := hadd
            refine ⟨fun i hi => ?_, ?_⟩
            · cases i with
              | zero =>
                simp only [List.getD_cons_zero, hadd']
                exact ⟨Int.natCast_nonneg v, by simpa using hv⟩
              | succ i' => exact hxs i' (Nat.lt_of_succ_lt_succ hi)
            · simp only [List.map_cons, packBase, hadd', Int.toNat_natCast, hpk]

theorem packNatChk_spec (B M : ℕ) : ∀ xs : List ℕ,
    (packNatChk B M xs).1 = true →
    (∀ i < xs.length, xs.getD i 0 ≤ M) ∧ (packNatChk B M xs).2 = packBase B xs
  | [], _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | x :: xs, hok => by
    revert hok
    unfold packNatChk
    cases hr : packNatChk B M xs with
    | mk ok acc =>
      cases ok with
      | false => intro hok; simp at hok
      | true =>
        obtain ⟨hxs, hpk⟩ := packNatChk_spec B M xs (by rw [hr])
        rw [hr] at hpk; dsimp only at hpk
        cases hle : Nat.ble x M with
        | false => intro hok; simp at hok
        | true =>
          intro _
          simp only [↓reduceIte]
          have hx : x ≤ M := Nat.le_of_ble_eq_true hle
          refine ⟨fun i hi => ?_, ?_⟩
          · cases i with
            | zero => simpa using hx
            | succ i' => exact hxs i' (Nat.lt_of_succ_lt_succ hi)
          · simp only [packBase, hpk]

theorem ivToMidRad_spec {x : ℝ} {iv : Iv} (hx : InIv x iv) :
    |(S : ℝ) * x - ((ivToMidRad iv).1 : ℝ)| ≤ ((ivToMidRad iv).2 : ℝ) := by
  have hle : iv.1 ≤ iv.2 := by exact_mod_cast (hx.1.trans hx.2)
  unfold ivToMidRad; dsimp only
  have hfd : fdiv (Int.add iv.1 iv.2) 2 = (iv.1 + iv.2) / 2 := fdiv_eq_ediv (by decide)
  rw [hfd]
  have h1 : (iv.1 + iv.2) / 2 ≤ iv.2 := by omega
  have h2 : iv.2 - (iv.1 + iv.2) / 2 ≥ (iv.1 + iv.2) / 2 - iv.1 := by omega
  have htoNat : (((Int.sub iv.2 ((iv.1 + iv.2) / 2)).toNat : ℕ) : ℤ) = iv.2 - (iv.1 + iv.2) / 2 := by
    change ((iv.2 - (iv.1 + iv.2) / 2).toNat : ℤ) = _
    exact Int.toNat_of_nonneg (by omega)
  have hR : (((Int.sub iv.2 ((iv.1 + iv.2) / 2)).toNat : ℕ) : ℝ) = (iv.2 : ℝ) - (((iv.1 + iv.2) / 2 : ℤ) : ℝ) := by
    have h1' : ((((Int.sub iv.2 ((iv.1 + iv.2) / 2)).toNat : ℕ) : ℤ) : ℝ) = ((iv.2 - (iv.1 + iv.2) / 2 : ℤ) : ℝ) :=
      congrArg (Int.cast (R := ℝ)) htoNat
    rw [Int.cast_natCast, Int.cast_sub] at h1'
    exact h1'
  have hloR : (2 : ℝ) * (((iv.1 + iv.2) / 2 : ℤ) : ℝ) - (iv.2 : ℝ) ≤ (iv.1 : ℝ) := by
    have : 2 * ((iv.1 + iv.2) / 2) - iv.2 ≤ iv.1 := by omega
    exact_mod_cast this
  rw [hR, abs_le]
  constructor <;> linarith [hx.1, hx.2]

theorem splitMidRad_len : ∀ xs : List Iv,
    (splitMidRad xs).1.length = xs.length ∧
    (splitMidRad xs).2.1.length = xs.length ∧
    (splitMidRad xs).2.2.1.length = xs.length ∧
    (splitMidRad xs).2.2.2.length = xs.length
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3, h4⟩ := splitMidRad_len xs
    unfold splitMidRad
    cases hmr : ivToMidRad x with | mk m r =>
    cases hrec : splitMidRad xs with | mk ms rest =>
    rcases rest with ⟨rs, mas, hs⟩
    rw [hrec] at h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem splitMidRad_getD : ∀ (xs : List Iv) (i : ℕ), i < xs.length →
    (splitMidRad xs).1.getD i 0 = (ivToMidRad (xs.getD i ivZero)).1 ∧
    (splitMidRad xs).2.1.getD i 0 = (ivToMidRad (xs.getD i ivZero)).2 ∧
    (splitMidRad xs).2.2.1.getD i 0 = (ivToMidRad (xs.getD i ivZero)).1.natAbs ∧
    (splitMidRad xs).2.2.2.getD i 0 = (ivToMidRad (xs.getD i ivZero)).1.natAbs + (ivToMidRad (xs.getD i ivZero)).2
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _ => by
    unfold splitMidRad
    cases hmr : ivToMidRad x with | mk m r =>
    cases hrec : splitMidRad xs with | mk ms rest =>
    rcases rest with ⟨rs, mas, hs⟩
    simp [hmr]
  | x :: xs, i + 1, hi => by
    have ih := splitMidRad_getD xs i (Nat.lt_of_succ_lt_succ hi)
    unfold splitMidRad
    cases hmr : ivToMidRad x with | mk m r =>
    cases hrec : splitMidRad xs with | mk ms rest =>
    rcases rest with ⟨rs, mas, hs⟩
    rw [hrec] at ih
    simpa [List.getD_cons_succ] using ih

theorem scaleIvNatList_spec : ∀ (cs : List ℕ) (xs : List Iv) (fx : ℕ → ℝ),
    cs.length ≤ xs.length →
    (∀ i < cs.length, InIv (fx i) (xs.getD i ivZero)) →
    (scaleIvNatList cs xs).length = cs.length ∧
    ∀ i < cs.length, InIv ((cs.getD i 0 : ℝ) * fx i) ((scaleIvNatList cs xs).getD i ivZero)
  | [], _, _, _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | c :: cs, [], _, hlen, _ => by simp at hlen
  | c :: cs, x :: xs, fx, hlen, hfx => by
    obtain ⟨hl, hg⟩ := scaleIvNatList_spec cs xs (fun i => fx (i + 1)) (Nat.le_of_succ_le_succ hlen)
      (fun i hi => by simpa using hfx (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨by simp [scaleIvNatList, hl], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [scaleIvNatList, List.getD_cons_zero]
      have hx := hfx 0 (Nat.succ_pos _)
      simp only [List.getD_cons_zero] at hx
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      refine ⟨?_, ?_⟩
      · change ((x.1 * (c : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * ((c : ℝ) * fx 0)
        push_cast; nlinarith [hx.1]
      · change (S : ℝ) * ((c : ℝ) * fx 0) ≤ ((x.2 * (c : ℤ) : ℤ) : ℝ)
        push_cast; nlinarith [hx.2]
    | succ i' =>
      simp only [scaleIvNatList, List.getD_cons_succ]
      exact hg i' (Nat.lt_of_succ_lt_succ hi)

theorem prefixSumsGo_spec : ∀ (xs : List ℤ) (acc : ℤ),
    (prefixSumsGo acc xs).length = xs.length ∧
    ∀ k < xs.length, (prefixSumsGo acc xs).getD k 0 = acc + ∑ i ∈ Finset.range (k + 1), xs.getD i 0
  | [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | x :: xs, acc => by
    obtain ⟨hl, hg⟩ := prefixSumsGo_spec xs (Int.add acc x)
    refine ⟨by simp only [prefixSumsGo, List.length_cons]; exact congrArg Nat.succ hl, fun k hk => ?_⟩
    cases k with
    | zero =>
      change Int.add acc x = acc + ∑ i ∈ Finset.range 1, (x :: xs).getD i 0
      rw [Finset.sum_range_one]
      rfl
    | succ k' =>
      rw [Finset.sum_range_succ']
      simp only [prefixSumsGo, List.getD_cons_zero, List.getD_cons_succ]
      rw [hg k' (Nat.lt_of_succ_lt_succ hk)]
      change (acc + x) + (∑ i ∈ Finset.range (k' + 1), xs.getD i 0) =
        acc + ((∑ i ∈ Finset.range (k' + 1), xs.getD i 0) + x)
      ring

theorem prefixSums_spec (xs : List ℤ) :
    (prefixSums xs).length = xs.length ∧
    ∀ k < xs.length, (prefixSums xs).getD k 0 = ∑ i ∈ Finset.range (k + 1), xs.getD i 0 := by
  obtain ⟨hl, hg⟩ := prefixSumsGo_spec xs 0
  exact ⟨hl, fun k hk => by simpa [prefixSums] using hg k hk⟩

theorem listNatAdd_spec : ∀ (xs ys : List ℕ), xs.length = ys.length →
    (listNatAdd xs ys).length = xs.length ∧
    ∀ k < xs.length, (listNatAdd xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0
  | [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    obtain ⟨hl, hg⟩ := listNatAdd_spec xs ys (Nat.succ.inj h)
    refine ⟨by simp [listNatAdd, hl], fun k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k' => exact hg k' (Nat.lt_of_succ_lt_succ hk)

theorem unbiasDivPrefix_spec (MAI MBI : ℤ) (MAMB : ℕ) :
    ∀ (k0 : ℕ) (ds ls : List ℕ) (pAs pBs : List ℤ) (rads : List ℕ),
      ls.length = ds.length → pAs.length = ds.length → pBs.length = ds.length → rads.length = ds.length →
      (unbiasDivPrefix MAI MBI MAMB k0 ds ls pAs pBs rads).length = ds.length ∧
      ∀ i < ds.length,
        let mid : ℤ := (ls.getD i 0 : ℤ) - MBI * pAs.getD i 0 - MAI * pBs.getD i 0 - (((k0 + i + 1) * MAMB : ℕ) : ℤ)
        let r : ℤ := (rads.getD i 0 : ℤ)
        (unbiasDivPrefix MAI MBI MAMB k0 ds ls pAs pBs rads).getD i ivZero =
          (fdiv (mid - r) (ds.getD i 0), cdiv (mid + r) (ds.getD i 0))
  | _, [], [], [], [], [], _, _, _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k0, d :: ds, l :: ls, pA :: pAs, pB :: pBs, rad :: rads, h1, h2, h3, h4 => by
    obtain ⟨hl, hg⟩ := unbiasDivPrefix_spec MAI MBI MAMB (Nat.add k0 1) ds ls pAs pBs rads
      (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (Nat.succ.inj h4)
    refine ⟨by simp [unbiasDivPrefix, hl], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [unbiasDivPrefix, List.getD_cons_zero, Nat.add_zero]
      rfl
    | succ i' =>
      simp only [unbiasDivPrefix, List.getD_cons_succ]
      have h := hg i' (Nat.lt_of_succ_lt_succ hi)
      have heq : Nat.add k0 1 + i' = k0 + (i' + 1) := by change k0 + 1 + i' = _; omega
      simpa [heq] using h
  | _, [], _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, _, _, h2, _, _ => by simp at h2
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _ => by simp at h3
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by simp at h4

theorem biased_conv_unbias {n k : ℕ} (hk : k < n) {MA MB : ℕ}
    {as bs : List ℤ} (ha : as.length = n) (hb : bs.length = n)
    (haB : ∀ i < n, 0 ≤ as.getD i 0 + (MA : ℤ))
    (hbB : ∀ j < n, 0 ≤ bs.getD j 0 + (MB : ℤ)) :
    (natConvCoeff (as.map fun x => (x + (MA : ℤ)).toNat) (bs.map fun x => (x + (MB : ℤ)).toNat) k : ℤ)
      - (MB : ℤ) * (∑ i ∈ Finset.range (k + 1), as.getD i 0)
      - (MA : ℤ) * (∑ j ∈ Finset.range (k + 1), bs.getD j 0)
      - (((k + 1) * (MA * MB) : ℕ) : ℤ) =
    ∑ i ∈ Finset.range (k + 1), as.getD i 0 * bs.getD (k - i) 0 := by
  have hma : (as.map fun x => (x + (MA : ℤ)).toNat).length = n := by simp [ha]
  have hmb : (bs.map fun x => (x + (MB : ℤ)).toNat).length = n := by simp [hb]
  rw [natConvCoeff_prefix hma hmb hk, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (((as.map fun x => (x + (MA : ℤ)).toNat).getD i 0 *
        (bs.map fun x => (x + (MB : ℤ)).toNat).getD (k - i) 0 : ℕ) : ℤ) =
      as.getD i 0 * bs.getD (k - i) 0 + (MB : ℤ) * as.getD i 0 +
        (MA : ℤ) * bs.getD (k - i) 0 + (MA : ℤ) * (MB : ℤ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hin : i < n := lt_of_le_of_lt hik hk
    have hkn : k - i < n := by omega
    have hga : ((as.map fun x => (x + (MA : ℤ)).toNat).getD i 0 : ℤ) = as.getD i 0 + (MA : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < as.length), Option.map_some, Option.getD_some]
      have h0 := haB i hin
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < as.length), Option.getD_some] at h0
      exact Int.toNat_of_nonneg h0
    have hgb : ((bs.map fun x => (x + (MB : ℤ)).toNat).getD (k - i) 0 : ℤ) = bs.getD (k - i) 0 + (MB : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : k - i < bs.length), Option.map_some, Option.getD_some]
      have h0 := hbB (k - i) hkn
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k - i < bs.length), Option.getD_some] at h0
      exact Int.toNat_of_nonneg h0
    rw [Nat.cast_mul, hga, hgb]; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrevB : ∑ i ∈ Finset.range (k + 1), bs.getD (k - i) 0 = ∑ j ∈ Finset.range (k + 1), bs.getD j 0 := by
    simpa using Finset.sum_range_reflect (fun j => bs.getD j 0) (k + 1)
  rw [hrevB]; push_cast; ring

theorem conv_err_bound {k : ℕ} {fx fy : ℕ → ℝ} {mA mB : ℕ → ℤ} {rA rB : ℕ → ℕ}
    (hA : ∀ i ≤ k, |fx i - (mA i : ℝ)| ≤ (rA i : ℝ))
    (hB : ∀ j ≤ k, |fy j - (mB j : ℝ)| ≤ (rB j : ℝ)) :
    |(∑ i ∈ Finset.range (k + 1), fx i * fy (k - i)) -
      (∑ i ∈ Finset.range (k + 1), (mA i : ℝ) * (mB (k - i) : ℝ))| ≤
    (∑ i ∈ Finset.range (k + 1), (rA i : ℝ) * (((mB (k - i)).natAbs + rB (k - i) : ℕ) : ℝ)) +
    (∑ i ∈ Finset.range (k + 1), ((mA i).natAbs : ℝ) * (rB (k - i) : ℝ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki : k - i ≤ k := by omega
  have h1 := hA i hik
  have h2 := hB (k - i) hki
  have hfy : |fy (k - i)| ≤ ((mB (k - i)).natAbs : ℝ) + (rB (k - i) : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub (fy (k - i)) (mB (k - i) : ℝ)
    have hab : |(mB (k - i) : ℝ)| = ((mB (k - i)).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    linarith
  have hma : |(mA i : ℝ)| = ((mA i).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hdecomp : fx i * fy (k - i) - (mA i : ℝ) * (mB (k - i) : ℝ) =
      (fx i - (mA i : ℝ)) * fy (k - i) + (mA i : ℝ) * (fy (k - i) - (mB (k - i) : ℝ)) := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hma, Nat.cast_add]
  have hmul1 : |fx i - (mA i : ℝ)| * |fy (k - i)| ≤ (rA i : ℝ) * (((mB (k - i)).natAbs : ℝ) + (rB (k - i) : ℝ)) :=
    mul_le_mul h1 hfy (abs_nonneg _) (Nat.cast_nonneg _)
  have hmul2 : ((mA i).natAbs : ℝ) * |fy (k - i) - (mB (k - i) : ℝ)| ≤ ((mA i).natAbs : ℝ) * (rB (k - i) : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

end Trace86.Fmm

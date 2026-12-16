module

public import Trace86.FmmPanelSound3
import Trace86.FmmNatFastSound7b


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

def LocalPolyEncl (f : ℝ → ℝ) (m h : ℝ) (L : LocalPoly) : Prop :=
  L.length = P_ORD + 1 ∧
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ c : ℕ → ℝ,
      (∀ j ≤ P_ORD, InIv (c j) (L.getD j ivZero)) ∧
      f (m + h * u) = ∑ j ∈ Finset.range (P_ORD + 1), c j * u ^ j

noncomputable def nodesNegTwoPot (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (ids : List Nat) (x : ℝ) : ℝ :=
  ids.foldl (fun acc id =>
    let nd := (getTree id).1
    acc + (-2) * ∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) 0

theorem nodesNegTwoPot_nil (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (x : ℝ) :
    nodesNegTwoPot e G getTree [] x = 0 := rfl

theorem nodesNegTwoPot_cons (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (id : Nat) (ids : List Nat) (x : ℝ) :
    nodesNegTwoPot e G getTree (id :: ids) x =
      (-2) * (∑ k ∈ Finset.Ico (getTree id).1.1 (getTree id).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
      nodesNegTwoPot e G getTree ids x := by
  suffices ∀ (l : List Nat) (a : ℝ),
      l.foldl (fun acc i => acc + (-2) * ∑ k ∈ Finset.Ico (getTree i).1.1 (getTree i).1.2.1,
        ∫ y, Real.log |x - y| * pwPiece e G k y) a =
      a + l.foldl (fun acc i => acc + (-2) * ∑ k ∈ Finset.Ico (getTree i).1.1 (getTree i).1.2.1,
        ∫ y, Real.log |x - y| * pwPiece e G k y) 0 by
    unfold nodesNegTwoPot
    simp only [List.foldl_cons, zero_add]
    exact this ids _
  intro l
  induction l with
  | nil => intro a; simp
  | cons y ys ih =>
    intro a
    simp only [List.foldl_cons, zero_add]
    rw [ih, ih ((-2) * _)]
    ring

theorem nodesNegTwoPot_append (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (xs ys : List Nat) (x : ℝ) :
    nodesNegTwoPot e G getTree (xs ++ ys) x =
      nodesNegTwoPot e G getTree xs x + nodesNegTwoPot e G getTree ys x := by
  induction xs with
  | nil => simp [nodesNegTwoPot_nil]
  | cons a as ih => simp [nodesNegTwoPot_cons, ih, add_assoc]

theorem nodesNegTwoPot_reverse (e G : ℕ → ℝ) (getTree : Nat → TreeNode) (xs : List Nat) (x : ℝ) :
    nodesNegTwoPot e G getTree xs.reverse x = nodesNegTwoPot e G getTree xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil, ih]
    ring

theorem LocalPolyEncl_zero (m h : ℝ) : LocalPolyEncl (fun _ => 0) m h localPolyZero := by
  refine ⟨List.length_replicate, fun u _ => ⟨fun _ => 0, fun j _ => ?_, by simp⟩⟩
  by_cases hj : j < (localPolyZero).length
  · have hget : localPolyZero.getD j ivZero = ivZero := by
      simp only [List.getD_eq_getElem?_getD, localPolyZero, List.getElem?_replicate,
        show j < P_ORD + 1 by simpa [localPolyZero] using hj, ↓reduceIte, Option.getD_some]
    rw [hget]; exact InIv_zero
  · have hget : localPolyZero.getD j ivZero = ivZero := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    rw [hget]; exact InIv_zero

theorem LocalPolyEncl_add {f g : ℝ → ℝ} {m h : ℝ} {L1 L2 : LocalPoly}
    (h1 : LocalPolyEncl f m h L1) (h2 : LocalPolyEncl g m h L2) :
    LocalPolyEncl (fun x => f x + g x) m h (listIvAdd L1 L2) := by
  obtain ⟨hl1, hf⟩ := h1; obtain ⟨hl2, hg⟩ := h2
  refine ⟨by rw [listIvAdd_length (by omega), hl1], fun u hu => ?_⟩
  obtain ⟨c1, hc1, hf1⟩ := hf u hu
  obtain ⟨c2, hc2, hg2⟩ := hg u hu
  refine ⟨fun j => c1 j + c2 j, fun j hj => ?_, ?_⟩
  · rw [listIvAdd_getD (by omega) (by omega)]
    exact InIv_add (hc1 j hj) (hc2 j hj)
  · dsimp only; rw [hf1, hg2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

theorem scalePow2List_spec : ∀ (xs : List Iv) (c : ℕ → ℝ) (k0 : ℕ),
    k0 + xs.length ≤ P_ORD + 1 →
    (∀ i < xs.length, InIv (c (k0 + i)) (xs.getD i ivZero)) →
    (scalePow2List xs k0).length = xs.length ∧
    ∀ i < xs.length, InIv (c (k0 + i) / (2 : ℝ) ^ (k0 + i)) ((scalePow2List xs k0).getD i ivZero) := by
  intro xs
  induction xs with
  | nil => intro c k0 _ _; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons x xs ih =>
    intro c k0 hk0 hc
    obtain ⟨hlen, hget⟩ := ih c (k0 + 1) (by simp at hk0 ⊢; omega) (fun i hi => by
      have h := hc (i + 1) (Nat.succ_lt_succ hi)
      simpa [show k0 + (i + 1) = k0 + 1 + i by omega] using h)
    refine ⟨by simp [scalePow2List, hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [scalePow2List, List.getD_cons_zero, Nat.add_zero]
      have hpw : pow2Small k0 = 2 ^ k0 := pow2Small_spec (by simp at hk0; omega)
      have hsc := InIv_scalePos (num := 1) (den := pow2Small k0) (by rw [hpw]; positivity) (by simpa using hc 0 (Nat.succ_pos _))
      convert hsc using 1
      rw [hpw]; push_cast; ring
    | succ i' =>
      simp only [scalePow2List, List.getD_cons_succ]
      have h := hget i' (Nat.lt_of_succ_lt_succ hi)
      simpa [show k0 + 1 + i' = k0 + (i' + 1) by omega] using h

theorem l2lShiftRow_spec {Ls : List Iv} {f : ℕ → ℝ} {sign : Int}
    (hsign : sign = 1 ∨ sign = -1) (hLs : ∀ k ≤ P_ORD, InIv (f k) (Ls.getD k ivZero)) :
    ∀ (j n k0 : ℕ) (base : ℝ) (acc : Iv),
      j ≤ k0 → k0 + n ≤ P_ORD + 1 → InIv base acc →
      InIv (base + ∑ k ∈ Finset.Ico k0 (k0 + n), ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * f k)
        (l2lShiftRow Ls sign j n k0 acc) := by
  intro j n
  induction n with
  | zero => intro k0 base acc _ _ hacc; simpa [l2lShiftRow] using hacc
  | succ n ih =>
    intro k0 base acc hjk0 hkn hacc
    have hk0P : k0 ≤ P_ORD := by omega
    have hbin : (binomRow k0).getD j 0 = Nat.choose k0 j := binomRow_spec hk0P hjk0
    set cInt : Int := if sign < 0 && (k0 - j) % 2 == 1 then -(((binomRow k0).getD j 0 : Nat) : Int)
        else (((binomRow k0).getD j 0 : Nat) : Int)
    have hcoeff : (cInt : ℝ) = ((Nat.choose k0 j : ℕ) : ℝ) * (sign : ℝ) ^ (k0 - j) := by
      dsimp only [cInt]
      rw [hbin]
      rcases hsign with rfl | rfl
      · simp
      · by_cases hodd : (k0 - j) % 2 = 1
        · have hcond : (decide ((-1 : Int) < 0) && ((k0 - j) % 2 == 1)) = true := by simp [hodd]
          rw [ite_eq_left hcond]
          obtain ⟨t, ht⟩ : ∃ t, k0 - j = 2 * t + 1 := ⟨(k0 - j) / 2, by omega⟩
          rw [ht, pow_succ, pow_mul]; push_cast; norm_num
        · have hev : (k0 - j) % 2 = 0 := by omega
          rw [ite_eq_right (by simp [hev])]
          obtain ⟨t, ht⟩ : ∃ t, k0 - j = 2 * t := ⟨(k0 - j) / 2, by omega⟩
          rw [ht, pow_mul]; push_cast; norm_num
    have hterm := InIv_scaleInt cInt (hLs k0 hk0P)
    rw [hcoeff] at hterm
    have hrec := ih (k0 + 1) (base + ((Nat.choose k0 j : ℕ) : ℝ) * (sign : ℝ) ^ (k0 - j) * f k0)
      (ivAdd acc _) (by omega) (by omega) (InIv_add hacc hterm)
    unfold l2lShiftRow; dsimp only
    convert hrec using 1
    rw [show k0 + (n + 1) = (k0 + 1) + n by omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k0 < k0 + 1 + n)]
    ring

theorem l2lShiftRows_spec {Ls : List Iv} {f : ℕ → ℝ} {sign : Int}
    (hsign : sign = 1 ∨ sign = -1) (hLs : ∀ k ≤ P_ORD, InIv (f k) (Ls.getD k ivZero)) :
    ∀ (n j0 : ℕ), j0 + n ≤ P_ORD + 1 →
      (l2lShiftRows Ls sign n j0).length = n ∧
      ∀ i < n, InIv (∑ k ∈ Finset.Ico (j0 + i) (P_ORD + 1),
          ((Nat.choose k (j0 + i) : ℕ) : ℝ) * (sign : ℝ) ^ (k - (j0 + i)) * f k)
        ((l2lShiftRows Ls sign n j0).getD i ivZero) := by
  intro n
  induction n with
  | zero => intro j0 _; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro j0 hj0
    obtain ⟨hlen, hget⟩ := ih (j0 + 1) (by omega)
    refine ⟨by simp [l2lShiftRows, hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [l2lShiftRows, List.getD_cons_zero, Nat.add_zero]
      have hrow := l2lShiftRow_spec hsign hLs j0 (P_ORD + 1 - j0) j0 0 ivZero le_rfl (by omega) InIv_zero
      simpa [show j0 + (P_ORD + 1 - j0) = P_ORD + 1 by omega] using hrow
    | succ i' =>
      simp only [l2lShiftRows, List.getD_cons_succ]
      have h := hget i' (Nat.lt_of_succ_lt_succ hi)
      simpa [show j0 + 1 + i' = j0 + (i' + 1) by omega] using h

theorem l2lShiftHalf_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly} {sign : Int}
    (hsign : sign = 1 ∨ sign = -1) (hL : LocalPolyEncl f m h L) :
    LocalPolyEncl f (m + (sign : ℝ) * (h / 2)) (h / 2) (l2lShiftHalf L sign) := by
  obtain ⟨hLlen, hf⟩ := hL
  unfold l2lShiftHalf; dsimp only
  cases hkr : kronL2LShiftOpt (scalePow2List L 0) sign with
  | none =>
    refine ⟨?_, fun v hv => ?_⟩
    · have hrows_len : ∀ (Ls : List Iv) (s : Int) (n j0 : ℕ), (l2lShiftRows Ls s n j0).length = n := by
        intro Ls s n; induction n with
        | zero => intro j0; rfl
        | succ n ih => intro j0; simp [l2lShiftRows, ih]
      exact hrows_len _ _ (P_ORD + 1) 0
    · set u := ((sign : ℝ) + v) / 2
      have hu : |u| ≤ 1 := by
        have hs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
        dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |(sign : ℝ) + v| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        linarith
      obtain ⟨c, hc, hfeq⟩ := hf u hu
      obtain ⟨_, hLs⟩ := scalePow2List_spec L c 0 (by omega) (fun i hi => by simpa using hc i (by omega))
      obtain ⟨_, hrows⟩ := l2lShiftRows_spec hsign (fun k hk => by simpa using hLs k (by omega)) (P_ORD + 1) 0 le_rfl
      refine ⟨fun j => ∑ k ∈ Finset.Ico j (P_ORD + 1), ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * (c k / (2 : ℝ) ^ k),
        fun j hj => by simpa using hrows j (by omega), ?_⟩
      have harg : m + (sign : ℝ) * (h / 2) + h / 2 * v = m + h * u := by dsimp [u]; ring
      rw [harg, hfeq]
      exact l2l_shift_half_eq P_ORD c (sign : ℝ) v
  | some res =>
    have hLsLen0 : (scalePow2List L 0).length = 15 := by
      have hsc := scalePow2List_spec L (fun _ => 0) 0 (by omega)
      have hlenGo : ∀ (xs : List Iv) (k : ℕ), (scalePow2List xs k).length = xs.length := by
        intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro k; simp [scalePow2List, ih]
      rw [hlenGo, hLlen]; rfl
    refine ⟨?_, fun v hv => ?_⟩
    · obtain ⟨c0, hc0, _⟩ := hf 0 (by norm_num)
      obtain ⟨_, hLs0⟩ := scalePow2List_spec L c0 0 (by omega) (fun i hi => by simpa using hc0 i (by omega))
      exact (kronL2LShiftOpt_spec hLsLen0 hsign (fun k hk => by simpa using hLs0 k (by omega)) hkr).1
    · set u := ((sign : ℝ) + v) / 2
      have hu : |u| ≤ 1 := by
        have hs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
        dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |(sign : ℝ) + v| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        linarith
      obtain ⟨c, hc, hfeq⟩ := hf u hu
      obtain ⟨_, hLs⟩ := scalePow2List_spec L c 0 (by omega) (fun i hi => by simpa using hc i (by omega))
      obtain ⟨_, hkrg⟩ := kronL2LShiftOpt_spec hLsLen0 hsign (fun k hk => by simpa using hLs k (by omega)) hkr
      refine ⟨fun j => ∑ k ∈ Finset.Ico j (P_ORD + 1), ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * (c k / (2 : ℝ) ^ k),
        fun j hj => hkrg j (by change j ≤ 14 at hj; omega), ?_⟩
      have harg : m + (sign : ℝ) * (h / 2) + h / 2 * v = m + h * u := by dsimp [u]; ring
      rw [harg, hfeq]
      exact l2l_shift_half_eq P_ORD c (sign : ℝ) v

theorem LocalPolyEncl_to_Poly3Encl {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hL : LocalPolyEncl f m h L) :
    let l0 := L.getD 0 ivZero
    let l1 := L.getD 1 ivZero
    let l2 := L.getD 2 ivZero
    let l3 := L.getD 3 ivZero
    let lTail := sumAbsHi (L.drop 4)
    Poly3Encl f m h ((l0.1 - lTail, l0.2 + lTail), l1, l2, l3) := by
  obtain ⟨hLlen, hf⟩ := hL
  dsimp only
  intro u hu
  obtain ⟨c, hc, hfeq⟩ := hf u hu
  set tailR := ∑ j ∈ Finset.range (P_ORD + 1 - 4), c (j + 4) * u ^ (j + 4)
  have hsplit : ∑ j ∈ Finset.range (P_ORD + 1), c j * u ^ j =
      (c 0 + tailR) + c 1 * u + c 2 * u ^ 2 + c 3 * u ^ 3 := by
    have h1 := Finset.sum_range_add (fun j => c j * u ^ j) 4 (P_ORD + 1 - 4)
    rw [show 4 + (P_ORD + 1 - 4) = P_ORD + 1 by decide] at h1
    rw [h1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have hsh : ∑ x ∈ Finset.range (P_ORD + 1 - 4), c (4 + x) * u ^ (4 + x) = tailR :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]
    rw [hsh]; ring
  have htail_le : (S : ℝ) * |tailR| ≤ (sumAbsHi (L.drop 4) : ℝ) := by
    have hlen4 : (L.drop 4).length = P_ORD + 1 - 4 := by rw [List.length_drop, hLlen]
    have hbd := sumAbsHi_bound (L.drop 4) (fun j => c (j + 4)) (fun j hj => by
      rw [hlen4] at hj
      have hget : (L.drop 4).getD j ivZero = L.getD (j + 4) ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 4 j]
      rw [hget]; exact hc (j + 4) (by omega))
    rw [hlen4] at hbd
    refine (mul_le_mul_of_nonneg_left ?_ Sr_pos.le).trans hbd
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg u) hu (j + 4))
  have hc0 := hc 0 (Nat.zero_le _)
  have habs := abs_le.mp (by rwa [← abs_of_pos Sr_pos, ← abs_mul] at htail_le)
  refine ⟨c 0 + tailR, c 1, c 2, c 3, ?_, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), by rw [hfeq, hsplit]⟩
  refine ⟨?_, ?_⟩ <;> (push_cast; linarith [hc0.1, hc0.2, habs.1, habs.2])

theorem sum_integral_log_mul_pwPiece_run {N : ℕ} {e G : ℕ → ℝ}
    (he : ∀ k < N, e k < e (k + 1)) {r0 r1 : ℕ} (h01 : r0 < r1) (h1N : r1 ≤ N) (x : ℝ) :
    ∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y =
      G r0 * Hd (x - e r0) - G r1 * Hd (x - e r1) +
      ∑ i ∈ Finset.Ico r0 (r1 + 1),
        ((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i) := by
  have hpiece : ∀ k ∈ Finset.Ico r0 r1,
      ∫ y, Real.log |x - y| * pwPiece e G k y =
        (G k * Hd (x - e k) - G (k + 1) * Hd (x - e (k + 1))) +
        (slope e G k * Hk (x - e k) - slope e G k * Hk (x - e (k + 1))) := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    rw [integral_log_mul_pwPiece (he k (lt_of_lt_of_le hk'.2 h1N)) x]; ring
  rw [Finset.sum_congr rfl hpiece, Finset.sum_add_distrib]
  congr 1
  ·
    have htel := Finset.sum_Ico_sub (fun k => -(G k * Hd (x - e k))) h01.le
    have hrew : ∑ k ∈ Finset.Ico r0 r1, (G k * Hd (x - e k) - G (k + 1) * Hd (x - e (k + 1))) =
        ∑ k ∈ Finset.Ico r0 r1, (-(G (k + 1) * Hd (x - e (k + 1))) - -(G k * Hd (x - e k))) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, htel]; ring
  ·
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hA : ∑ i ∈ Finset.Ico r0 (r1 + 1), (if i < r1 then slope e G i else 0) * Hk (x - e i) =
        ∑ k ∈ Finset.Ico r0 r1, slope e G k * Hk (x - e k) := by
      rw [Finset.sum_Ico_succ_top h01.le, ite_eq_right (lt_irrefl r1), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_Ico.mp hk).2]
    have hB : ∑ i ∈ Finset.Ico r0 (r1 + 1), (if r0 < i then slope e G (i - 1) else 0) * Hk (x - e i) =
        ∑ k ∈ Finset.Ico r0 r1, slope e G k * Hk (x - e (k + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : r0 < r1 + 1), ite_eq_right (lt_irrefl r0), zero_mul, zero_add]
      rw [← Finset.sum_Ico_add' (fun i => (if r0 < i then slope e G (i - 1) else 0) * Hk (x - e i)) r0 r1 1]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [ite_eq_left (by omega : r0 < k + 1), Nat.add_sub_cancel]
    rw [hA, hB, ← Finset.sum_sub_distrib]

end Trace86.Fmm

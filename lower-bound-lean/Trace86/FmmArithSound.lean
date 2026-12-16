module

public import AuxCommon.LogDivSound
public import Trace86.FmmArith
public import Trace86.ClosedForm
import Trace86.Reduction


@[expose] public section

namespace Trace86.Fmm

open AuxCore AuxCommon Real

def InIv (x : ℝ) (iv : Iv) : Prop :=
  (iv.1 : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (iv.2 : ℝ)

theorem S_pos : 0 < S := logS_pos
theorem Sr_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
theorem SI_pos : (0 : Int) < SI := by unfold SI; exact_mod_cast S_pos
theorem SI_cast : (SI : ℝ) = (S : ℝ) := by simp [SI, S]

theorem fdiv_eq_ediv {a : Int} {b : Nat} (hb : 0 < b) :
    fdiv a b = Int.ediv a (b : Int) := by
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    cases b with
    | zero => omega
    | succ b' => rfl

theorem cdiv_eq_neg_ediv {a : Int} {b : Nat} (hb : 0 < b) :
    cdiv a b = -(Int.ediv (-a) (b : Int)) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      unfold cdiv; dsimp only
      change Int.ofNat ((0 + (b - 1)) / b) = -(Int.ediv 0 (b : Int))
      have h0 : (0 + (b - 1)) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]; change 0 = -(0 / (b : Int)); simp
    | succ m' =>
      cases b with
      | zero => omega
      | succ b' =>
        unfold cdiv; dsimp only
        change Int.ofNat ((m' + 1 + (b' + 1 - 1)) / (b' + 1)) = _
        have h1 : (m' + 1 + (b' + 1 - 1)) / (b' + 1) = m' / (b' + 1) + 1 := by
          rw [show m' + 1 + (b' + 1 - 1) = m' + (b' + 1) by omega, Nat.add_div_right _ (by omega)]
        rw [h1]
        change Int.ofNat (m' / (b' + 1) + 1) = -(Int.ediv (Int.negSucc m') (Int.ofNat (b' + 1)))
        rfl
  | negSucc m =>
    unfold cdiv; dsimp only
    change Int.negOfNat ((m + 1) / b) = -(Int.ofNat ((m + 1) / b))
    exact Int.negOfNat_eq

theorem fshrS_eq_ediv (a : Int) : fshrS a = Int.ediv a SI :=
  fdiv_eq_ediv (a := a) S_pos

theorem cshrS_eq_neg_ediv (a : Int) : cshrS a = -(Int.ediv (-a) SI) := by
  have hSm1 : Sm1 = Nat.sub S 1 := rfl
  have h : cshrS a = cdiv a S := by cases a <;> simp [cshrS, cdiv, hSm1]
  rw [h, cdiv_eq_neg_ediv S_pos]; rfl

theorem fdiv_le {a : Int} {b : Nat} (hb : 0 < b) :
    ((fdiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [fdiv_eq_ediv hb]
  have hbZ : (0 : Int) < (b : Int) := by exact_mod_cast hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : Int.ediv a (b : Int) * (b : Int) ≤ a := by
    change a / (b : Int) * (b : Int) ≤ a
    have hmod := Int.emod_nonneg a hbZ.ne'
    have hdiv := Int.mul_ediv_add_emod a (b : Int)
    rw [Int.mul_comm] at hdiv
    linarith
  rw [le_div_iff₀ hbR]
  exact_mod_cast h1

theorem le_cdiv {a : Int} {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Int) : ℝ) := by
  rw [cdiv_eq_neg_ediv hb]
  have h := fdiv_le (a := -a) hb
  rw [fdiv_eq_ediv hb] at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem fshrS_le (a : Int) : ((fshrS a : Int) : ℝ) ≤ (a : ℝ) / (S : ℝ) := by
  change ((fdiv a S : Int) : ℝ) ≤ _; exact fdiv_le (a := a) S_pos

theorem le_cshrS (a : Int) : (a : ℝ) / (S : ℝ) ≤ ((cshrS a : Int) : ℝ) := by
  have h : cshrS a = cdiv a S := by
    have hSm1 : Sm1 = Nat.sub S 1 := rfl
    cases a <;> simp [cshrS, cdiv, hSm1]
  rw [h]; exact le_cdiv (a := a) S_pos

theorem InIv_zero : InIv 0 ivZero := by
  simp [InIv, ivZero]

theorem InIv_one : InIv 1 ivOne := by
  simp [InIv, ivOne, SI_cast]

theorem InIv_pt (x : Int) : InIv ((x : ℝ) / (S : ℝ)) (ivPt x) := by
  simp only [InIv, ivPt]
  rw [mul_div_cancel₀ _ Sr_pos.ne']
  exact ⟨le_rfl, le_rfl⟩

theorem InIv_add {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x + y) (ivAdd a b) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  refine ⟨?_, ?_⟩
  · change ((a.1 + b.1 : Int) : ℝ) ≤ _; push_cast; linarith
  · change _ ≤ ((a.2 + b.2 : Int) : ℝ); push_cast; linarith

theorem InIv_sub {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x - y) (ivSub a b) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  refine ⟨?_, ?_⟩
  · change ((a.1 - b.2 : Int) : ℝ) ≤ _; push_cast; linarith
  · change _ ≤ ((a.2 - b.1 : Int) : ℝ); push_cast; linarith

theorem InIv_neg {x : ℝ} {a : Iv} (hx : InIv x a) :
    InIv (-x) (ivNeg a) := by
  rcases hx with ⟨hx1, hx2⟩
  refine ⟨?_, ?_⟩
  · change ((-a.2 : Int) : ℝ) ≤ _; push_cast; linarith
  · change _ ≤ ((-a.1 : Int) : ℝ); push_cast; linarith

theorem InIv_abs_le {x : ℝ} {a : Iv} (hx : InIv x a) :
    (S : ℝ) * |x| ≤ (ivAbsHi a : ℝ) := by
  rcases hx with ⟨hx1, hx2⟩
  change (S : ℝ) * |x| ≤ ((max (-a.1) a.2 : Int) : ℝ)
  rw [Int.cast_max, Int.cast_neg]
  rw [show (S : ℝ) * |x| = |(S : ℝ) * x| by rw [abs_mul, abs_of_pos Sr_pos]]
  rw [abs_le]
  constructor
  · have := le_max_left (-(a.1 : ℝ)) (a.2 : ℝ); linarith
  · have := le_max_right (-(a.1 : ℝ)) (a.2 : ℝ); linarith

theorem min4_le_1 (a b c d : Int) : min4 a b c d ≤ a :=
  (min_le_left _ _).trans (min_le_left _ _)
theorem min4_le_2 (a b c d : Int) : min4 a b c d ≤ b :=
  (min_le_left _ _).trans (min_le_right _ _)
theorem min4_le_3 (a b c d : Int) : min4 a b c d ≤ c :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem min4_le_4 (a b c d : Int) : min4 a b c d ≤ d :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem le_max4_1 (a b c d : Int) : a ≤ max4 a b c d :=
  (le_max_left _ _).trans (le_max_left _ _)
theorem le_max4_2 (a b c d : Int) : b ≤ max4 a b c d :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem le_max4_3 (a b c d : Int) : c ≤ max4 a b c d :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_max4_4 (a b c d : Int) : d ≤ max4 a b c d :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem mul_mem_corners {u v a b c d : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ u * v ∧
      u * v ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : ∀ y, c ≤ y → y ≤ d →
      min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    intro y hy1 hy2
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
        (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha),
        (mul_le_mul_of_nonpos_left hy1 ha).trans (le_max_left _ _)⟩
  have h2 : ∀ y, c ≤ y → y ≤ d →
      min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    intro y hy1 hy2
    rcases le_total 0 b with hb | hb
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hb),
        (mul_le_mul_of_nonneg_left hy2 hb).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hb),
        (mul_le_mul_of_nonpos_left hy1 hb).trans (le_max_left _ _)⟩
  have ha := h1 v hv.1 hv.2
  have hb := h2 v hv.1 hv.2
  rcases le_total 0 v with hv0 | hv0
  · have hlo : a * v ≤ u * v := mul_le_mul_of_nonneg_right hu.1 hv0
    have hhi : u * v ≤ b * v := mul_le_mul_of_nonneg_right hu.2 hv0
    exact ⟨((min_le_left _ _).trans ha.1).trans hlo, hhi.trans (hb.2.trans (le_max_right _ _))⟩
  · have hlo : b * v ≤ u * v := mul_le_mul_of_nonpos_right hu.2 hv0
    have hhi : u * v ≤ a * v := mul_le_mul_of_nonpos_right hu.1 hv0
    exact ⟨((min_le_right _ _).trans hb.1).trans hlo, hhi.trans (ha.2.trans (le_max_left _ _))⟩

private theorem fshrS_ofNat_negSucc (a b : ℕ) :
    Int.negOfNat (Nat.div (Nat.add (Nat.mul a (Nat.add b 1)) Sm1) S) = fshrS (Int.ofNat a * Int.negSucc b) := by
  have hSm1 : Sm1 = S - 1 := rfl
  have hS : 0 < S := S_pos
  cases a with
  | zero =>
    rw [show Int.ofNat 0 * Int.negSucc b = 0 by simp]
    change Int.negOfNat ((0 * (b + 1) + Sm1) / S) = fshrS 0
    rw [Nat.zero_mul, Nat.zero_add, hSm1, Nat.div_eq_of_lt (by omega)]; rfl
  | succ a' =>
    have hm : 0 < (a' + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hmul : Int.ofNat (a' + 1) * Int.negSucc b = Int.negSucc ((a' + 1) * (b + 1) - 1) := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      have hsub : (((a' + 1) * (b + 1) - 1 : ℕ) : ℤ) = ((a' + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hsub]; push_cast; ring
    rw [hmul]
    change Int.negOfNat (((a' + 1) * (b + 1) + Sm1) / S) = Int.negSucc (((a' + 1) * (b + 1) - 1) / S)
    have hdiv : ((a' + 1) * (b + 1) + Sm1) / S = ((a' + 1) * (b + 1) - 1) / S + 1 := by
      rw [hSm1, show (a' + 1) * (b + 1) + (S - 1) = ((a' + 1) * (b + 1) - 1) + S by omega, Nat.add_div_right _ hS]
    rw [hdiv]; rfl

private theorem cshrS_ofNat_negSucc (a b : ℕ) :
    Int.negOfNat (Nat.div (Nat.mul a (Nat.add b 1)) S) = cshrS (Int.ofNat a * Int.negSucc b) := by
  have hSm1 : Sm1 = S - 1 := rfl
  have hS : 0 < S := S_pos
  cases a with
  | zero =>
    rw [show Int.ofNat 0 * Int.negSucc b = 0 by simp]
    change Int.negOfNat ((0 * (b + 1)) / S) = Int.ofNat ((0 + Sm1) / S)
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_div, hSm1, Nat.div_eq_of_lt (by omega)]; rfl
  | succ a' =>
    have hm : 0 < (a' + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hmul : Int.ofNat (a' + 1) * Int.negSucc b = Int.negSucc ((a' + 1) * (b + 1) - 1) := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      have hsub : (((a' + 1) * (b + 1) - 1 : ℕ) : ℤ) = ((a' + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hsub]; push_cast; ring
    rw [hmul]
    change Int.negOfNat (((a' + 1) * (b + 1)) / S) = Int.negOfNat ((((a' + 1) * (b + 1) - 1) + 1) / S)
    rw [Nat.sub_add_cancel hm]

private theorem fshrS_negSucc_ofNat (a b : ℕ) :
    Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.add a 1) b) Sm1) S) = fshrS (Int.negSucc a * Int.ofNat b) := by
  rw [Int.mul_comm, show Nat.mul (Nat.add a 1) b = Nat.mul b (Nat.add a 1) from Nat.mul_comm _ _]
  exact fshrS_ofNat_negSucc b a

private theorem cshrS_negSucc_ofNat (a b : ℕ) :
    Int.negOfNat (Nat.div (Nat.mul (Nat.add a 1) b) S) = cshrS (Int.negSucc a * Int.ofNat b) := by
  rw [Int.mul_comm, show Nat.mul (Nat.add a 1) b = Nat.mul b (Nat.add a 1) from Nat.mul_comm _ _]
  exact cshrS_ofNat_negSucc b a

theorem ivMul_eq_corners {x y : Iv} (hx : x.1 ≤ x.2) (hy : y.1 ≤ y.2) :
    ivMul x y = (fshrS (min4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2)),
                 cshrS (max4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2))) := by
  have hminEq : ∀ {a b c d m : Int}, m ≤ a → m ≤ b → m ≤ c → m ≤ d →
      (m = a ∨ m = b ∨ m = c ∨ m = d) → min4 a b c d = m := by
    intro a b c d m ha hb hc hd heq
    apply le_antisymm
    · rcases heq with rfl | rfl | rfl | rfl
      · exact min4_le_1 _ _ _ _
      · exact min4_le_2 _ _ _ _
      · exact min4_le_3 _ _ _ _
      · exact min4_le_4 _ _ _ _
    · unfold min4; exact le_min (le_min ha hb) (le_min hc hd)
  have hmaxEq : ∀ {a b c d m : Int}, a ≤ m → b ≤ m → c ≤ m → d ≤ m →
      (m = a ∨ m = b ∨ m = c ∨ m = d) → max4 a b c d = m := by
    intro a b c d m ha hb hc hd heq
    apply le_antisymm
    · unfold max4; exact max_le (max_le ha hb) (max_le hc hd)
    · rcases heq with rfl | rfl | rfl | rfl
      · exact le_max4_1 _ _ _ _
      · exact le_max4_2 _ _ _ _
      · exact le_max4_3 _ _ _ _
      · exact le_max4_4 _ _ _ _
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  dsimp only at hx hy ⊢
  rcases x1 with a1 | a1 <;> rcases x2 with a2 | a2 <;> rcases y1 with b1 | b1 <;> rcases y2 with b2 | b2
  all_goals try (exfalso; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy; omega)
  · have hmin : min4 (Int.ofNat a1 * Int.ofNat b1) (Int.ofNat a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.ofNat b1) (Int.ofNat a2 * Int.ofNat b2) = Int.ofNat (a1 * b1) :=
      hminEq (by simp [Int.ofNat_eq_natCast]) (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (Or.inl (by simp [Int.ofNat_eq_natCast]))
    have hmax : max4 (Int.ofNat a1 * Int.ofNat b1) (Int.ofNat a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.ofNat b1) (Int.ofNat a2 * Int.ofNat b2) = Int.ofNat (a2 * b2) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast] at hx hy ⊢; push_cast; nlinarith)
        (by simp [Int.ofNat_eq_natCast])
        (Or.inr (Or.inr (Or.inr (by simp [Int.ofNat_eq_natCast]))))
    rw [hmin, hmax]; rfl
  · have hmin : min4 (Int.ofNat a1 * Int.negSucc b1) (Int.ofNat a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.ofNat b2) = Int.ofNat a2 * Int.negSucc b1 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inr (Or.inl rfl)))
    have hmax : max4 (Int.ofNat a1 * Int.negSucc b1) (Int.ofNat a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.ofNat b2) = Int.ofNat (a2 * b2) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp [Int.ofNat_eq_natCast])
        (Or.inr (Or.inr (Or.inr (by simp [Int.ofNat_eq_natCast]))))
    rw [hmin, hmax]; exact Prod.ext (fshrS_ofNat_negSucc a2 b1) rfl
  · have hmin : min4 (Int.ofNat a1 * Int.negSucc b1) (Int.ofNat a1 * Int.negSucc b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.negSucc b2) = Int.ofNat a2 * Int.negSucc b1 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inr (Or.inl rfl)))
    have hmax : max4 (Int.ofNat a1 * Int.negSucc b1) (Int.ofNat a1 * Int.negSucc b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.negSucc b2) = Int.ofNat a1 * Int.negSucc b2 :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inl rfl))
    rw [hmin, hmax]; exact Prod.ext (fshrS_ofNat_negSucc a2 b1) (cshrS_ofNat_negSucc a1 b2)
  · have hmin : min4 (Int.negSucc a1 * Int.ofNat b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.ofNat b1) (Int.ofNat a2 * Int.ofNat b2) = Int.negSucc a1 * Int.ofNat b2 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inl rfl))
    have hmax : max4 (Int.negSucc a1 * Int.ofNat b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.ofNat a2 * Int.ofNat b1) (Int.ofNat a2 * Int.ofNat b2) = Int.ofNat (a2 * b2) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp [Int.ofNat_eq_natCast])
        (Or.inr (Or.inr (Or.inr (by simp [Int.ofNat_eq_natCast]))))
    rw [hmin, hmax]; exact Prod.ext (fshrS_negSucc_ofNat a1 b2) rfl
  · rfl
  · have hmin : min4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.negSucc b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.negSucc b2) = Int.ofNat a2 * Int.negSucc b1 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inr (Or.inl rfl)))
    have hmax : max4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.negSucc b2)
        (Int.ofNat a2 * Int.negSucc b1) (Int.ofNat a2 * Int.negSucc b2) = Int.ofNat ((a1 + 1) * (b1 + 1)) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring_nf; exact le_rfl)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (Or.inl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring))
    rw [hmin, hmax]; exact Prod.ext (fshrS_ofNat_negSucc a2 b1) rfl
  · have hmin : min4 (Int.negSucc a1 * Int.ofNat b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.negSucc a2 * Int.ofNat b1) (Int.negSucc a2 * Int.ofNat b2) = Int.negSucc a1 * Int.ofNat b2 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inl rfl))
    have hmax : max4 (Int.negSucc a1 * Int.ofNat b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.negSucc a2 * Int.ofNat b1) (Int.negSucc a2 * Int.ofNat b2) = Int.negSucc a2 * Int.ofNat b1 :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inr (Or.inl rfl)))
    rw [hmin, hmax]; exact Prod.ext (fshrS_negSucc_ofNat a1 b2) (cshrS_negSucc_ofNat a2 b1)
  · have hmin : min4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.negSucc a2 * Int.negSucc b1) (Int.negSucc a2 * Int.ofNat b2) = Int.negSucc a1 * Int.ofNat b2 :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        le_rfl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; nlinarith)
        (Or.inr (Or.inl rfl))
    have hmax : max4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.ofNat b2)
        (Int.negSucc a2 * Int.negSucc b1) (Int.negSucc a2 * Int.ofNat b2) = Int.ofNat ((a1 + 1) * (b1 + 1)) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring_nf; exact le_rfl)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (Or.inl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring))
    rw [hmin, hmax]; exact Prod.ext (fshrS_negSucc_ofNat a1 b2) rfl
  · have hmin : min4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.negSucc b2)
        (Int.negSucc a2 * Int.negSucc b1) (Int.negSucc a2 * Int.negSucc b2) = Int.ofNat ((a2 + 1) * (b2 + 1)) :=
      hminEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring_nf; exact le_rfl)
        (Or.inr (Or.inr (Or.inr (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring))))
    have hmax : max4 (Int.negSucc a1 * Int.negSucc b1) (Int.negSucc a1 * Int.negSucc b2)
        (Int.negSucc a2 * Int.negSucc b1) (Int.negSucc a2 * Int.negSucc b2) = Int.ofNat ((a1 + 1) * (b1 + 1)) :=
      hmaxEq (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring_nf; exact le_rfl)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hx hy ⊢; push_cast; nlinarith)
        (Or.inl (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring))
    rw [hmin, hmax]; rfl

theorem InIv_mul {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x * y) (ivMul a b) := by
  have ha_le : a.1 ≤ a.2 := by exact_mod_cast (hx.1.trans hx.2)
  have hb_le : b.1 ≤ b.2 := by exact_mod_cast (hy.1.trans hy.2)
  rw [ivMul_eq_corners ha_le hb_le]
  have hc := mul_mem_corners hx hy
  have hSr := Sr_pos
  have hprod : ((S : ℝ) * x) * ((S : ℝ) * y) / (S : ℝ) = (S : ℝ) * (x * y) := by
    field_simp [hSr.ne']
  unfold InIv
  dsimp only
  constructor
  · refine (fshrS_le _).trans ?_
    rw [← hprod]
    apply div_le_div_of_nonneg_right _ hSr.le
    have hcast : ((min4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : Int) : ℝ) =
        min (min ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2)) (min ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2)) := by
      unfold min4; push_cast; rfl
    rw [hcast]; exact hc.1
  · refine le_trans ?_ (le_cshrS _)
    rw [← hprod]
    apply div_le_div_of_nonneg_right _ hSr.le
    have hcast : ((max4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2) : Int) : ℝ) =
        max (max ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2)) (max ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2)) := by
      unfold max4; push_cast; rfl
    rw [hcast]; exact hc.2

theorem InIv_scalePos {x : ℝ} {a : Iv} {num den : Nat} (hden : 0 < den) (hx : InIv x a) :
    InIv (x * (num : ℝ) / (den : ℝ)) (ivScalePos a num den) := by
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold InIv ivScalePos
  dsimp only
  constructor
  · refine (fdiv_le hden).trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
    change ((a.1 * (num : Int) : Int) : ℝ) ≤ _
    push_cast
    have := mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg num)
    linarith
  · refine le_trans ?_ (le_cdiv hden)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
    change _ ≤ ((a.2 * (num : Int) : Int) : ℝ)
    push_cast
    have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg num)
    linarith

theorem InIv_scaleInt {x : ℝ} {a : Iv} (c : Int) (hx : InIv x a) :
    InIv ((c : ℝ) * x) (ivScaleInt a c) := by
  unfold InIv ivScaleInt
  cases c with
  | ofNat cn =>
    have hcR : (0 : ℝ) ≤ (cn : ℝ) := Nat.cast_nonneg cn
    dsimp only
    change ((a.1 * (cn : Int) : Int) : ℝ) ≤ (S : ℝ) * (((cn : Int) : ℝ) * x) ∧
      (S : ℝ) * (((cn : Int) : ℝ) * x) ≤ ((a.2 * (cn : Int) : Int) : ℝ)
    push_cast
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  | negSucc cn =>
    have hcR : ((Int.negSucc cn : Int) : ℝ) ≤ 0 := by
      rw [Int.negSucc_eq]; push_cast; linarith [(Nat.cast_nonneg cn : (0 : ℝ) ≤ cn)]
    dsimp only
    change ((a.2 * Int.negSucc cn : Int) : ℝ) ≤ _ ∧ _ ≤ ((a.1 * Int.negSucc cn : Int) : ℝ)
    push_cast
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

theorem ivDivPos_eq_ediv {x y : Iv} (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    ivDivPos x y =
      (if 0 ≤ x.1 then Int.ediv (x.1 * SI) y.2 else Int.ediv (x.1 * SI) y.1,
       if 0 ≤ x.2 then -(Int.ediv (-(x.2 * SI)) y.1) else -(Int.ediv (-(x.2 * SI)) y.2)) := by
  have hy1eq : (y.1.toNat : Int) = y.1 := Int.toNat_of_nonneg (le_of_lt hy1)
  have hy2eq : (y.2.toNat : Int) = y.2 := Int.toNat_of_nonneg (le_of_lt hy2)
  have hy1p : 0 < y.1.toNat := by omega
  have hy2p : 0 < y.2.toNat := by omega
  have hnegMul : ∀ m : ℕ, Int.negSucc m * SI = Int.negSucc (Nat.sub (Nat.mul (Nat.add m 1) S) 1) := by
    intro m
    have hge : 1 ≤ (m + 1) * S := Nat.mul_pos (Nat.succ_pos m) S_pos
    rw [Int.negSucc_eq, Int.negSucc_eq]
    change -((m : Int) + 1) * (S : Int) = -((((m + 1) * S - 1 : ℕ) : Int) + 1)
    have hcast : ((((m + 1) * S - 1 : ℕ) : Int) + 1) = (((m + 1) * S : ℕ) : Int) := by
      exact_mod_cast Nat.sub_add_cancel hge
    rw [hcast]; push_cast; ring
  unfold ivDivPos
  apply Prod.ext
  · cases hx1 : x.1 with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte]
      rw [← hy2eq, ← fdiv_eq_ediv hy2p]; rfl
    | negSucc m =>
      have hneg : ¬((0 : Int) ≤ Int.negSucc m) := by omega
      simp only [hneg, ↓reduceIte]
      rw [← hy1eq, ← fdiv_eq_ediv hy1p, hnegMul m]; rfl
  · cases hx2 : x.2 with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte]
      rw [← hy1eq, ← cdiv_eq_neg_ediv hy1p]; rfl
    | negSucc m =>
      have hneg : ¬((0 : Int) ≤ Int.negSucc m) := by omega
      simp only [hneg, ↓reduceIte]
      rw [← hy2eq, ← cdiv_eq_neg_ediv hy2p, hnegMul m]; unfold cdiv; dsimp only
      have hge : 1 ≤ (m + 1) * S := Nat.mul_pos (Nat.succ_pos m) S_pos
      have hsub : Nat.add (Nat.sub (Nat.mul (Nat.add m 1) S) 1) 1 = Nat.mul (Nat.add m 1) S :=
        Nat.sub_add_cancel hge
      rw [hsub]; rfl

theorem InIv_divPos {x y : ℝ} {a b : Iv} (hb1 : 0 < b.1) (hx : InIv x a) (hy : InIv y b) :
    InIv (x / y) (ivDivPos a b) := by
  have hb1R : (0 : ℝ) < b.1 := by exact_mod_cast hb1
  have hyS : 0 < (S : ℝ) * y := lt_of_lt_of_le hb1R hy.1
  have hyPos : 0 < y := pos_of_mul_pos_right hyS Sr_pos.le
  have hb2 : 0 < b.2 := by
    have : (b.1 : ℝ) ≤ (b.2 : ℝ) := hy.1.trans hy.2
    exact_mod_cast lt_of_lt_of_le hb1R this
  have hb2R : (0 : ℝ) < b.2 := by exact_mod_cast hb2
  have heq : (S : ℝ) * (x / y) = ((S : ℝ) * x * (S : ℝ)) / ((S : ℝ) * y) := by
    field_simp [Sr_pos.ne', hyPos.ne']
  rw [ivDivPos_eq_ediv hb1 hb2]
  unfold InIv
  dsimp only
  constructor
  · split_ifs with ha1
    · have ha1R : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha1
      have h1 : Int.ediv (a.1 * SI) b.2 * b.2 ≤ a.1 * SI := by
        change (a.1 * SI) / b.2 * b.2 ≤ a.1 * SI
        have hmod := Int.emod_nonneg (a.1 * SI) hb2.ne'
        have hdiv := Int.mul_ediv_add_emod (a.1 * SI) b.2
        rw [Int.mul_comm] at hdiv
        linarith
      have h1R : ((Int.ediv (a.1 * SI) b.2 : Int) : ℝ) ≤ ((a.1 : ℝ) * S) / (b.2 : ℝ) := by
        rw [le_div_iff₀ hb2R]; simpa [SI_cast] using (show ((Int.ediv (a.1 * SI) b.2 * b.2 : Int) : ℝ) ≤ ((a.1 * SI : Int) : ℝ) by exact_mod_cast h1)
      refine h1R.trans ?_
      rw [heq]
      have hnum : (a.1 : ℝ) * S ≤ (S : ℝ) * x * S := mul_le_mul_of_nonneg_right hx.1 Sr_pos.le
      exact (div_le_div_of_nonneg_right hnum hb2R.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (le_trans ha1R hx.1) Sr_pos.le) hyS hy.2)
    · have ha1R : (a.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha1)
      have h1 : Int.ediv (a.1 * SI) b.1 * b.1 ≤ a.1 * SI := by
        change (a.1 * SI) / b.1 * b.1 ≤ a.1 * SI
        have hmod := Int.emod_nonneg (a.1 * SI) hb1.ne'
        have hdiv := Int.mul_ediv_add_emod (a.1 * SI) b.1
        rw [Int.mul_comm] at hdiv
        linarith
      have h1R : ((Int.ediv (a.1 * SI) b.1 : Int) : ℝ) ≤ ((a.1 : ℝ) * S) / (b.1 : ℝ) := by
        rw [le_div_iff₀ hb1R]; simpa [SI_cast] using (show ((Int.ediv (a.1 * SI) b.1 * b.1 : Int) : ℝ) ≤ ((a.1 * SI : Int) : ℝ) by exact_mod_cast h1)
      refine h1R.trans ?_
      rw [heq, div_le_div_iff₀ hb1R hyS]
      have h1' : (a.1 : ℝ) * S * ((S : ℝ) * y) ≤ (a.1 : ℝ) * S * b.1 :=
        mul_le_mul_of_nonpos_left hy.1 (mul_nonpos_of_nonpos_of_nonneg ha1R Sr_pos.le)
      have h2' : (a.1 : ℝ) * S * b.1 ≤ (S : ℝ) * x * S * b.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1 Sr_pos.le) hb1R.le
      linarith
  · split_ifs with ha2
    · have ha2R : (0 : ℝ) ≤ a.2 := by exact_mod_cast ha2
      have h1 : Int.ediv (-(a.2 * SI)) b.1 * b.1 ≤ -(a.2 * SI) := by
        change (-(a.2 * SI)) / b.1 * b.1 ≤ -(a.2 * SI)
        have hmod := Int.emod_nonneg (-(a.2 * SI)) hb1.ne'
        have hdiv := Int.mul_ediv_add_emod (-(a.2 * SI)) b.1
        rw [Int.mul_comm] at hdiv
        linarith
      have h1R : ((a.2 : ℝ) * S) / (b.1 : ℝ) ≤ ((-(Int.ediv (-(a.2 * SI)) b.1) : Int) : ℝ) := by
        rw [div_le_iff₀ hb1R]
        have hcast : ((Int.ediv (-(a.2 * SI)) b.1 * b.1 : Int) : ℝ) ≤ ((-(a.2 * SI) : Int) : ℝ) := by exact_mod_cast h1
        push_cast at hcast ⊢; rw [SI_cast] at hcast; linarith
      refine le_trans ?_ h1R
      rw [heq, div_le_div_iff₀ hyS hb1R]
      have h1' : (S : ℝ) * x * S * b.1 ≤ (a.2 : ℝ) * S * b.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 Sr_pos.le) hb1R.le
      have h2' : (a.2 : ℝ) * S * b.1 ≤ (a.2 : ℝ) * S * ((S : ℝ) * y) :=
        mul_le_mul_of_nonneg_left hy.1 (mul_nonneg ha2R Sr_pos.le)
      linarith
    · have ha2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha2)
      have h1 : Int.ediv (-(a.2 * SI)) b.2 * b.2 ≤ -(a.2 * SI) := by
        change (-(a.2 * SI)) / b.2 * b.2 ≤ -(a.2 * SI)
        have hmod := Int.emod_nonneg (-(a.2 * SI)) hb2.ne'
        have hdiv := Int.mul_ediv_add_emod (-(a.2 * SI)) b.2
        rw [Int.mul_comm] at hdiv
        linarith
      have h1R : ((a.2 : ℝ) * S) / (b.2 : ℝ) ≤ ((-(Int.ediv (-(a.2 * SI)) b.2) : Int) : ℝ) := by
        rw [div_le_iff₀ hb2R]
        have hcast : ((Int.ediv (-(a.2 * SI)) b.2 * b.2 : Int) : ℝ) ≤ ((-(a.2 * SI) : Int) : ℝ) := by exact_mod_cast h1
        push_cast at hcast ⊢; rw [SI_cast] at hcast; linarith
      refine le_trans ?_ h1R
      rw [heq, div_le_div_iff₀ hyS hb2R]
      have h1' : (S : ℝ) * x * S * b.2 ≤ (a.2 : ℝ) * S * b.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 Sr_pos.le) hb2R.le
      have h2' : (a.2 : ℝ) * S * b.2 ≤ (a.2 : ℝ) * S * ((S : ℝ) * y) :=
        mul_le_mul_of_nonpos_left hy.2 (mul_nonpos_of_nonpos_of_nonneg ha2R Sr_pos.le)
      linarith

theorem InIv_logRat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt1 : a < b * 2 ^ 128) (hlt2 : b ≤ a * 2 ^ 128) :
    InIv (Real.log ((a : ℝ) / b)) (ivLogRat a b) :=
  logDiv_sound ha hb hlt1 hlt2

theorem InIv_c34 : InIv (3 / 4 : ℝ) c34Iv := by
  unfold InIv c34Iv
  dsimp only
  constructor
  · have h := fdiv_le (a := 3 * SI) (b := 4) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith
  · have h := le_cdiv (a := 3 * SI) (b := 4) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith

theorem InIv_c1136 : InIv (11 / 36 : ℝ) c1136Iv := by
  unfold InIv c1136Iv
  dsimp only
  constructor
  · have h := fdiv_le (a := 11 * SI) (b := 36) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith
  · have h := le_cdiv (a := 11 * SI) (b := 36) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith

theorem InIv_c25288 : InIv (25 / 288 : ℝ) c25288Iv := by
  unfold InIv c25288Iv
  dsimp only
  constructor
  · have h := fdiv_le (a := 25 * SI) (b := 288) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith
  · have h := le_cdiv (a := 25 * SI) (b := 288) (by decide)
    push_cast at h; rw [SI_cast] at h; linarith

theorem InIv_HkWithLog {tS : Int} {lg : Iv}
    (hlg : tS ≠ 0 → InIv (Real.log |(tS : ℝ) / (S : ℝ)|) lg) :
    InIv (Trace86.Hk ((tS : ℝ) / (S : ℝ))) (ivHkWithLog tS lg) := by
  unfold ivHkWithLog
  by_cases h0 : tS = 0
  · subst h0; simp [Trace86.Hk, InIv_zero]
  · have hb : (tS == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hat : (((tS.natAbs : Int) : ℝ) / (S : ℝ)) = |(tS : ℝ) / (S : ℝ)| := by
      rw [abs_div, abs_of_pos Sr_pos]; simp
    have hpt : InIv |(tS : ℝ) / (S : ℝ)| ((tS.natAbs : Int), (tS.natAbs : Int)) := by
      rw [← hat]; exact InIv_pt (tS.natAbs : Int)
    have ht2 := InIv_mul hpt hpt
    have hhalf := InIv_scalePos (num := 1) (den := 2) (by decide) (hlg h0)
    have hsub := InIv_sub hhalf InIv_c34
    have hres := InIv_mul ht2 hsub
    convert hres using 1
    unfold Trace86.Hk
    rw [show |(tS : ℝ) / (S : ℝ)| * |(tS : ℝ) / (S : ℝ)| = ((tS : ℝ) / (S : ℝ)) ^ 2 by rw [← sq, sq_abs]]
    ring

theorem InIv_LdWithLog {tS : Int} {lg : Iv}
    (hlg : tS ≠ 0 → InIv (Real.log |(tS : ℝ) / (S : ℝ)|) lg) :
    InIv (Trace86.Ld ((tS : ℝ) / (S : ℝ))) (ivLdWithLog tS lg) := by
  unfold ivLdWithLog
  by_cases h0 : tS = 0
  · subst h0; simp [Trace86.Ld, InIv_zero]
  · have hb : (tS == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hpt := InIv_pt tS
    have ht2 := InIv_mul hpt hpt
    have ht3 := InIv_mul ht2 hpt
    have h6 := InIv_scalePos (num := 1) (den := 6) (by decide) (hlg h0)
    have hsub := InIv_sub h6 InIv_c1136
    have hres := InIv_mul ht3 hsub
    dsimp [ivPt] at hres
    convert hres using 1
    unfold Trace86.Ld
    rw [Real.log_abs]
    ring

theorem InIv_LkWithLog {tS : Int} {lg : Iv}
    (hlg : tS ≠ 0 → InIv (Real.log |(tS : ℝ) / (S : ℝ)|) lg) :
    InIv (Trace86.Lk ((tS : ℝ) / (S : ℝ))) (ivLkWithLog tS lg) := by
  unfold ivLkWithLog
  by_cases h0 : tS = 0
  · subst h0; simp [Trace86.Lk, InIv_zero]
  · have hb : (tS == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hat : (((tS.natAbs : Int) : ℝ) / (S : ℝ)) = |(tS : ℝ) / (S : ℝ)| := by
      rw [abs_div, abs_of_pos Sr_pos]; simp
    have hpt : InIv |(tS : ℝ) / (S : ℝ)| ((tS.natAbs : Int), (tS.natAbs : Int)) := by
      rw [← hat]; exact InIv_pt (tS.natAbs : Int)
    have ht2 := InIv_mul hpt hpt
    have ht4 := InIv_mul ht2 ht2
    have h24 := InIv_scalePos (num := 1) (den := 24) (by decide) (hlg h0)
    have hsub := InIv_sub h24 InIv_c25288
    have hres := InIv_mul ht4 hsub
    convert hres using 1
    unfold Trace86.Lk
    have hab4 : |(tS : ℝ) / (S : ℝ)| ^ 4 = ((tS : ℝ) / (S : ℝ)) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [show (|(tS : ℝ) / (S : ℝ)| * |(tS : ℝ) / (S : ℝ)|) * (|(tS : ℝ) / (S : ℝ)| * |(tS : ℝ) / (S : ℝ)|) =
      |(tS : ℝ) / (S : ℝ)| ^ 4 by ring, hab4]
    ring

theorem InIv_Hk {tS : Int} (hlo : tS.natAbs < S * 2 ^ 128) (hhi : tS ≠ 0 → S ≤ tS.natAbs * 2 ^ 128) :
    InIv (Trace86.Hk ((tS : ℝ) / (S : ℝ))) (ivHk tS) := by
  unfold ivHk
  by_cases h0 : tS = 0
  · subst h0; simp [Trace86.Hk, InIv_zero]
  · have hb : (tS == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine InIv_HkWithLog fun _ => ?_
    have hpos : 0 < tS.natAbs := Int.natAbs_pos.mpr h0
    have heq : |(tS : ℝ) / (S : ℝ)| = (tS.natAbs : ℝ) / (S : ℝ) := by
      rw [abs_div, abs_of_pos Sr_pos]; simp
    rw [heq]
    exact InIv_logRat hpos S_pos hlo (hhi h0)

end Trace86.Fmm

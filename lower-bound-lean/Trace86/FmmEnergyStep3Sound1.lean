module

public import Trace86.FmmEnergyStep3
public import Trace86.FmmEnergySound2
public import Trace86.FmmPureNatSound2
public import Trace86.FmmPanelStep2L2LSound
import Trace86.FmmPanelStep2M2LSound

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma ivMul_ivZero (x : Iv) : ivMul x ivZero = ivZero := by
  rcases x with ⟨a, b⟩
  have hSm1 : Nat.div Sm1 S = 0 := by decide
  have h0 : Nat.div 0 S = 0 := by decide
  have hf0 : fshrS (min4 0 0 0 0) = 0 := by decide
  have hc0 : cshrS (max4 0 0 0 0) = 0 := by decide
  have hnm0 : ∀ n : Nat, Nat.mul n 0 = 0 := Nat.mul_zero
  have hna0 : ∀ n : Nat, Nat.add 0 n = n := Nat.zero_add
  have him0 : ∀ z : Int, Int.mul z 0 = 0 := Int.mul_zero
  have hnn0 : Int.negOfNat 0 = 0 := rfl
  have hon0 : Int.ofNat 0 = 0 := rfl
  cases a with
  | ofNat a1 =>
    cases b with
    | ofNat b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, h0, hSm1, hon0]
    | negSucc b1 => unfold ivMul ivZero; dsimp only; simp only [him0, hf0, hc0]
  | negSucc a1 =>
    cases b with
    | ofNat b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, hSm1, hnn0, hon0]
    | negSucc b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, h0, hSm1, hnn0]

private lemma ivNeg_ivZero : ivNeg ivZero = ivZero := rfl

private lemma ivSub_ivZero_left (x : Iv) : ivSub ivZero x = ivNeg x := by
  rcases x with ⟨a, b⟩
  exact Prod.ext (Int.zero_sub b) (Int.zero_sub a)

theorem evalSegAdjNat_eq (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 : Nat) :
    evalSegAdjNat getKnot getHeight getSlope k1 =
      evalSegPairNat getKnot getHeight getSlope k1 (Nat.add k1 1) := by
  unfold evalSegAdjNat evalSegPairNat
  have hne : Nat.beq k1 (Nat.add k1 1) = false := by
    cases h : Nat.beq k1 (Nat.add k1 1) with
    | false => rfl
    | true => have h' : k1 = k1 + 1 := Nat.eq_of_beq_eq_true h; omega
  rw [hne]; dsimp only
  have hsub0 : Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add k1 1)) = 0 := Int.sub_self _
  have hna0 : (0 : Int).natAbs = 0 := rfl
  have hbeq00 : Nat.beq 0 0 = true := rfl
  have htrip0 : evalSegTripletBiased 0 (0, 0) = (ivZero, ivZero, ivZero) := rfl
  rw [hsub0]
  simp only [hna0, hbeq00, htrip0, ivMul_ivZero, ivSub_ivZero_left, ivNeg_ivZero]
  cases h1 : Nat.beq (Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add (Nat.add k1 1) 1))).natAbs 0 with
  | true =>
    cases h2 : Nat.beq (Int.sub (getKnot k1) (getKnot (Nat.add (Nat.add k1 1) 1))).natAbs 0 <;> rfl
  | false =>
    cases h2 : Nat.beq (Int.sub (getKnot k1) (getKnot (Nat.add (Nat.add k1 1) 1))).natAbs 0 <;> rfl

private lemma int_negOfNat_cast_b (n : Nat) : ((Int.negOfNat n : Int) : ℝ) = -(n : ℝ) := by
  cases n <;> simp [Int.negOfNat]

private lemma nat_div_floor_b {a b : ℕ} : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · change ((a / 0 : ℕ) : ℝ) ≤ _; simp
  · change ((a / b : ℕ) : ℝ) ≤ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma nat_div_err1_b {a b : ℕ} (hb : 0 < b) :
    0 ≤ (a : ℝ) / (b : ℝ) - ((Nat.div a b : ℕ) : ℝ) ∧
    (a : ℝ) / (b : ℝ) - ((Nat.div a b : ℕ) : ℝ) ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdm := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  have hR : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  have hdiff : (a : ℝ) / (b : ℝ) - ((Nat.div a b : ℕ) : ℝ) = ((a % b : ℕ) : ℝ) / (b : ℝ) := by
    change (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) = _
    rw [hR]; field_simp [hbR.ne']; ring
  rw [hdiff]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hbR.le, (div_le_one hbR).mpr (Nat.cast_le.mpr hlt.le)⟩

private lemma nat_div_ceil_b {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at hdm; omega
  change (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * (b : ℝ)
  exact_mod_cast h1

def InBall (x : ℝ) (b : Ball) : Prop :=
  |(S : ℝ) * x - (if b.1 then -(b.2.1 : ℝ) else (b.2.1 : ℝ))| ≤ (b.2.2 : ℝ)

private lemma InBall_zero : InBall 0 ballZero := by
  simp [InBall, ballZero]

private lemma InBall_of_InIv {x : ℝ} {iv : Iv} (h : InIv x iv) : InBall x (ivToBall iv) := by
  rcases iv with ⟨lo, hi⟩; rcases h with ⟨h1, h2⟩
  cases lo with
  | ofNat a =>
    cases hi with
    | ofNat b =>
      unfold ivToBall InBall; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
      have hab : a ≤ b := by exact_mod_cast (h1.trans h2)
      have hsub : ((Nat.sub b a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
        change ((b - a : ℕ) : ℝ) = _; rw [Nat.cast_sub hab]
      rw [hsub, abs_of_nonneg (by linarith)]; linarith
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h1 h2
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  | negSucc a =>
    cases hi with
    | ofNat b =>
      unfold ivToBall InBall; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h1 h2
      rw [sub_zero]
      have hle1 : (Nat.add a 1 : ℝ) ≤ (maxNat (Nat.add a 1) b : ℝ) := by
        unfold maxNat; cases hb : Nat.ble (Nat.add a 1) b with
        | true => exact_mod_cast (Nat.ble_eq.mp hb)
        | false => exact le_rfl
      have hle2 : (b : ℝ) ≤ (maxNat (Nat.add a 1) b : ℝ) := by
        unfold maxNat; cases hb : Nat.ble (Nat.add a 1) b with
        | true => exact le_rfl
        | false =>
          have hgt : b < Nat.add a 1 := by by_contra hc; rw [Nat.ble_eq.mpr (by omega)] at hb; cases hb
          exact_mod_cast hgt.le
      exact abs_le.mpr ⟨by push_cast at hle1; linarith, by linarith⟩
    | negSucc b =>
      unfold ivToBall InBall; dsimp only; simp only [↓reduceIte]
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h1 h2
      have hba : b ≤ a := by
        have : -((a : ℝ) + 1) ≤ -((b : ℝ) + 1) := h1.trans h2
        exact_mod_cast (show (b : ℝ) ≤ (a : ℝ) by linarith)
      have hsub : ((Nat.sub a b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
        change ((a - b : ℕ) : ℝ) = _; rw [Nat.cast_sub hba]
      rw [hsub]; change |(S : ℝ) * x - -((b + 1 : ℕ) : ℝ)| ≤ _; push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma InIv_of_InBall {x : ℝ} {b : Ball} (h : InBall x b) : InIv x (ballToIv b) := by
  rcases b with ⟨neg, m, e⟩
  unfold InBall at h; dsimp only at h
  have ha := abs_le.mp h
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ha
    unfold ballToIv InIv; dsimp only
    refine ⟨?_, ?_⟩
    · change (((m : Int) - (e : Int) : Int) : ℝ) ≤ _; push_cast; linarith
    · change _ ≤ ((m + e : ℕ) : ℝ); push_cast; linarith
  | true =>
    simp only [↓reduceIte] at ha
    unfold ballToIv InIv; dsimp only
    rw [int_negOfNat_cast_b]
    refine ⟨?_, ?_⟩
    · change -((m + e : ℕ) : ℝ) ≤ _; push_cast; linarith
    · change _ ≤ (((e : Int) - (m : Int) : Int) : ℝ); push_cast; linarith

private lemma InBall_neg {x : ℝ} {b : Ball} (h : InBall x b) : InBall (-x) (ballNeg b) := by
  rcases b with ⟨neg, m, e⟩
  cases neg <;> (unfold InBall at h ⊢; unfold ballNeg; simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢)
  · rw [show (S : ℝ) * (-x) - -(m : ℝ) = -((S : ℝ) * x - (m : ℝ)) by ring, abs_neg]; exact h
  · rw [show (S : ℝ) * (-x) - (m : ℝ) = -((S : ℝ) * x - -(m : ℝ)) by ring, abs_neg]; exact h

private lemma InBall_add {x y : ℝ} {bx by_ : Ball} (hx : InBall x bx) (hy : InBall y by_) :
    InBall (x + y) (ballAdd bx by_) := by
  rcases bx with ⟨nx, mx, ex⟩; rcases by_ with ⟨ny, my, ey⟩
  unfold InBall at hx hy; dsimp only at hx hy
  have hsum : |(S : ℝ) * (x + y) -
      ((if nx then -(mx : ℝ) else (mx : ℝ)) + (if ny then -(my : ℝ) else (my : ℝ)))| ≤
      ((Nat.add ex ey : ℕ) : ℝ) := by
    rw [show (S : ℝ) * (x + y) - ((if nx then -(mx : ℝ) else (mx : ℝ)) + (if ny then -(my : ℝ) else (my : ℝ))) =
      ((S : ℝ) * x - (if nx then -(mx : ℝ) else (mx : ℝ))) + ((S : ℝ) * y - (if ny then -(my : ℝ) else (my : ℝ))) by ring]
    change _ ≤ ((ex + ey : ℕ) : ℝ); push_cast
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  have hcen : (if (ballAdd (nx, mx, ex) (ny, my, ey)).1 then -((ballAdd (nx, mx, ex) (ny, my, ey)).2.1 : ℝ)
      else ((ballAdd (nx, mx, ex) (ny, my, ey)).2.1 : ℝ)) =
      (if nx then -(mx : ℝ) else (mx : ℝ)) + (if ny then -(my : ℝ) else (my : ℝ)) := by
    cases nx <;> cases ny <;> unfold ballAdd <;> dsimp only <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · change ((mx + my : ℕ) : ℝ) = _; push_cast; rfl
    · cases h : Nat.ble my mx with
      | true =>
        have hle : my ≤ mx := Nat.ble_eq.mp h
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; change ((mx - my : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]; ring
      | false =>
        have hlt : mx < my := by by_contra hc; rw [Nat.ble_eq.mpr (by omega)] at h; cases h
        dsimp only; simp only [↓reduceIte]; change -((my - mx : ℕ) : ℝ) = _; rw [Nat.cast_sub hlt.le]; ring
    · cases h : Nat.ble my mx with
      | true =>
        have hle : my ≤ mx := Nat.ble_eq.mp h
        dsimp only; simp only [↓reduceIte]; change -((mx - my : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]; ring
      | false =>
        have hlt : mx < my := by by_contra hc; rw [Nat.ble_eq.mpr (by omega)] at h; cases h
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; change ((my - mx : ℕ) : ℝ) = _; rw [Nat.cast_sub hlt.le]; ring
    · change -((mx + my : ℕ) : ℝ) = _; push_cast; ring
  have herr : (ballAdd (nx, mx, ex) (ny, my, ey)).2.2 = Nat.add ex ey := by
    cases nx <;> cases ny <;> unfold ballAdd <;> dsimp only <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
    · cases Nat.ble my mx <;> rfl
    · cases Nat.ble my mx <;> rfl
  unfold InBall; rw [hcen, herr]; exact hsum

private lemma InBall_sub {x y : ℝ} {bx by_ : Ball} (hx : InBall x bx) (hy : InBall y by_) :
    InBall (x - y) (ballSub bx by_) := by
  rw [sub_eq_add_neg]; exact InBall_add hx (InBall_neg hy)

private lemma InBall_mul {x y : ℝ} {bx by_ : Ball} (hx : InBall x bx) (hy : InBall y by_) :
    InBall (x * y) (ballMul bx by_) := by
  rcases bx with ⟨nx, mx, ex⟩; rcases by_ with ⟨ny, my, ey⟩
  unfold InBall at hx hy; dsimp only at hx hy
  set X : ℝ := if nx then -(mx : ℝ) else (mx : ℝ)
  set Y : ℝ := if ny then -(my : ℝ) else (my : ℝ)
  set dx : ℝ := (S : ℝ) * x - X
  set dy : ℝ := (S : ℝ) * y - Y
  have hXabs : |X| = (mx : ℝ) := by cases nx <;> simp [X]
  have hYabs : |Y| = (my : ℝ) := by cases ny <;> simp [Y]
  have hXY : X * Y = if Bool.xor nx ny then -((Nat.mul mx my : ℕ) : ℝ) else ((Nat.mul mx my : ℕ) : ℝ) := by
    cases nx <;> cases ny <;>
      (simp only [X, Y, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq]; push_cast; ring)
  set m := Nat.div (Nat.mul mx my) S
  set cM : ℝ := if Bool.xor nx ny then -(m : ℝ) else (m : ℝ)
  have hdiv1 : |(X * Y) / (S : ℝ) - cM| ≤ 1 := by
    have he := nat_div_err1_b (a := Nat.mul mx my) S_pos
    rw [hXY]; dsimp only [cM]; cases Bool.xor nx ny <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · dsimp only [m]; rw [abs_of_nonneg he.1]; exact he.2
    · rw [show -((Nat.mul mx my : ℕ) : ℝ) / (S : ℝ) - -(m : ℝ) = -(((Nat.mul mx my : ℕ) : ℝ) / (S : ℝ) - (m : ℝ)) by ring,
          abs_neg]; dsimp only [m]; rw [abs_of_nonneg he.1]; exact he.2
  have hsplit : (S : ℝ) * (x * y) - cM =
      ((X * Y) / (S : ℝ) - cM) + (X * dy + (Y + dy) * dx) / (S : ℝ) := by
    have hSx : (S : ℝ) * x = X + dx := by dsimp [dx]; ring
    have hSy : (S : ℝ) * y = Y + dy := by dsimp [dy]; ring
    have h1 : (S : ℝ) * ((S : ℝ) * (x * y)) = (X + dx) * (Y + dy) := by
      calc (S : ℝ) * ((S : ℝ) * (x * y)) = ((S : ℝ) * x) * ((S : ℝ) * y) := by ring
        _ = (X + dx) * (Y + dy) := by rw [hSx, hSy]
    field_simp [Sr_pos.ne']
    nlinarith [h1]
  have hrem : |(X * dy + (Y + dy) * dx) / (S : ℝ)| ≤
      ((Nat.div (Nat.add (Nat.add (Nat.mul mx ey) (Nat.mul (Nat.add my ey) ex)) Sm1) S : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos Sr_pos]
    have hnum : |X * dy + (Y + dy) * dx| ≤ ((Nat.add (Nat.mul mx ey) (Nat.mul (Nat.add my ey) ex) : ℕ) : ℝ) := by
      have t1 := abs_add_le (X * dy) ((Y + dy) * dx)
      have t2 : |X * dy| ≤ (mx : ℝ) * (ey : ℝ) := by
        rw [abs_mul, hXabs]; exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
      have t3 : |(Y + dy) * dx| ≤ ((my : ℝ) + (ey : ℝ)) * (ex : ℝ) := by
        rw [abs_mul]
        have hYd : |Y + dy| ≤ (my : ℝ) + (ey : ℝ) := (abs_add_le Y dy).trans (by rw [hYabs]; linarith)
        exact mul_le_mul hYd hx (abs_nonneg _) (by positivity)
      change _ ≤ ((mx * ey + (my + ey) * ex : ℕ) : ℝ); push_cast; linarith
    have hSm : Sm1 = Nat.sub S 1 := rfl
    rw [hSm]
    exact (div_le_div_of_nonneg_right hnum Sr_pos.le).trans (nat_div_ceil_b S_pos)
  unfold InBall ballMul; dsimp only
  change |(S : ℝ) * (x * y) - cM| ≤ ((1 + Nat.div (Nat.add (Nat.add (Nat.mul mx ey) (Nat.mul (Nat.add my ey) ex)) Sm1) S : ℕ) : ℝ)
  push_cast; rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hdiv1 hrem)

private lemma InBall_biasedDiv {x : ℝ} {bLo bHi bias den : Nat} (hd : 0 < den)
    (h1 : (bLo : ℝ) - (bias : ℝ) ≤ (den : ℝ) * ((S : ℝ) * x))
    (h2 : (den : ℝ) * ((S : ℝ) * x) ≤ (bHi : ℝ) - (bias : ℝ)) :
    InBall x (ballBiasedDiv bLo bHi bias den) := by
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd
  have hle : bLo ≤ bHi := by exact_mod_cast (show (bLo : ℝ) ≤ (bHi : ℝ) by linarith)
  have hsubR : ((Nat.sub bHi bLo : ℕ) : ℝ) = (bHi : ℝ) - (bLo : ℝ) := by
    change ((bHi - bLo : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]
  have hgap : |(S : ℝ) * x - ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ)| ≤
      ((Nat.div (Nat.add (Nat.sub bHi bLo) (Nat.sub den 1)) den : ℕ) : ℝ) := by
    have hlo : ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) ≤ (S : ℝ) * x := (div_le_iff₀ hdR).mpr (by linarith)
    have hhi : (S : ℝ) * x ≤ ((bHi : ℝ) - (bias : ℝ)) / (den : ℝ) := (le_div_iff₀ hdR).mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hstep : (S : ℝ) * x - ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) ≤ ((Nat.sub bHi bLo : ℕ) : ℝ) / (den : ℝ) := by
      rw [sub_div] at hhi; rw [hsubR, sub_div, sub_div]; linarith
    exact hstep.trans (nat_div_ceil_b hd)
  unfold ballBiasedDiv InBall; dsimp only
  cases hb : Nat.ble bias bLo with
  | true =>
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    have hbl : bias ≤ bLo := Nat.ble_eq.mp hb
    have hs : ((Nat.sub bLo bias : ℕ) : ℝ) = (bLo : ℝ) - (bias : ℝ) := by
      change ((bLo - bias : ℕ) : ℝ) = _; rw [Nat.cast_sub hbl]
    have hd1 := nat_div_err1_b (a := Nat.sub bLo bias) hd
    have hdiv : |((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) - ((Nat.div (Nat.sub bLo bias) den : ℕ) : ℝ)| ≤ 1 := by
      rw [← hs, abs_of_nonneg hd1.1]; exact hd1.2
    change |(S : ℝ) * x - ((Nat.div (Nat.sub bLo bias) den : ℕ) : ℝ)| ≤
      ((1 + Nat.div (Nat.add (Nat.sub bHi bLo) (Nat.sub den 1)) den : ℕ) : ℝ)
    push_cast
    rw [show (S : ℝ) * x - ((Nat.div (Nat.sub bLo bias) den : ℕ) : ℝ) =
      ((S : ℝ) * x - ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ)) +
      (((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) - ((Nat.div (Nat.sub bLo bias) den : ℕ) : ℝ)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  | false =>
    dsimp only; simp only [↓reduceIte]
    have hlt : bLo < bias := by by_contra hc; rw [Nat.ble_eq.mpr (by omega)] at hb; cases hb
    have hs : ((Nat.sub bias bLo : ℕ) : ℝ) = (bias : ℝ) - (bLo : ℝ) := by
      change ((bias - bLo : ℕ) : ℝ) = _; rw [Nat.cast_sub hlt.le]
    have hd1 := nat_div_err1_b (a := Nat.sub bias bLo) hd
    have hdiv : |((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) - -((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ)| ≤ 1 := by
      rw [show ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) - -((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ) =
        -(((Nat.sub bias bLo : ℕ) : ℝ) / (den : ℝ) - ((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ)) by rw [hs]; ring,
        abs_neg, abs_of_nonneg hd1.1]; exact hd1.2
    change |(S : ℝ) * x - -((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ)| ≤
      ((1 + Nat.div (Nat.add (Nat.sub bHi bLo) (Nat.sub den 1)) den : ℕ) : ℝ)
    push_cast
    rw [show (S : ℝ) * x - -((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ) =
      ((S : ℝ) * x - ((bLo : ℝ) - (bias : ℝ)) / (den : ℝ)) +
      (((bLo : ℝ) - (bias : ℝ)) / (den : ℝ) - -((Nat.div (Nat.sub bias bLo) den : ℕ) : ℝ)) by ring]
    exact (abs_add_le _ _).trans (by linarith)

private lemma evalSegTripletBall_sound {tS : Int} {lg : Nat × Nat}
    (hlg : tS ≠ 0 →
      (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log |(tS : ℝ) / S| ∧
      (S : ℝ) * Real.log |(tS : ℝ) / S| ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ)) :
    let r := evalSegTripletBall tS lg
    InBall (Trace86.Hk ((tS : ℝ) / S)) r.1 ∧
    InBall (Trace86.Ld ((tS : ℝ) / S)) r.2.1 ∧
    InBall (Trace86.Lk ((tS : ℝ) / S)) r.2.2 := by
  have hB34 : (BIAS_34 : ℝ) = (LOG_BIAS : ℝ) / 2 + (3 / 4 : ℝ) * (S : ℝ) := by
    have h : 4 * BIAS_34 = 2 * LOG_BIAS + 3 * S := by decide
    have hR : (4 : ℝ) * (BIAS_34 : ℝ) = 2 * (LOG_BIAS : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
    linarith
  have hBLD6 : (BIAS_LD6 : ℝ) = 6 * (LOG_BIAS : ℝ) + 11 * (S : ℝ) := by
    have h : BIAS_LD6 = 6 * LOG_BIAS + 11 * S := by decide
    exact_mod_cast h
  have hBLK12 : (BIAS_LK12 : ℝ) = 12 * (LOG_BIAS : ℝ) + 25 * (S : ℝ) := by
    have h : BIAS_LK12 = 12 * LOG_BIAS + 25 * S := by decide
    exact_mod_cast h
  have hcore : ∀ (negT : Bool) (atVal : Nat), 0 < atVal →
      ((tS : ℝ) / S = if negT then -((atVal : ℝ) / S) else (atVal : ℝ) / S) →
      (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((atVal : ℝ) / S) →
      (S : ℝ) * Real.log ((atVal : ℝ) / S) ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) →
      let t2B : Ball := (false, Nat.div (Nat.mul atVal atVal) S, 1)
      let t3B := ballMul t2B (negT, atVal, 0)
      let t4B := ballMul t2B t2B
      let hkF := ballBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
      let ldF := ballBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36
      let lkF := ballBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288
      InBall (Trace86.Hk ((tS : ℝ) / S)) (ballMul t2B hkF) ∧
      InBall (Trace86.Ld ((tS : ℝ) / S)) (ballMul t3B ldF) ∧
      InBall (Trace86.Lk ((tS : ℝ) / S)) (ballMul t4B lkF) := by
    intro negT atVal _ htEq hL1 hL2
    dsimp only
    have ha0 : 0 ≤ (atVal : ℝ) / S := by positivity
    have ht1 : InBall ((tS : ℝ) / S) (negT, atVal, 0) := by
      unfold InBall; rw [htEq]; cases negT <;> simp [mul_div_cancel₀ _ Sr_pos.ne']
    have ht2 : InBall (((tS : ℝ) / S) ^ 2) (false, Nat.div (Nat.mul atVal atVal) S, 1) := by
      have hsq : ((tS : ℝ) / S) ^ 2 = ((atVal : ℝ) / S) ^ 2 := by rw [htEq]; cases negT <;> simp
      unfold InBall; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsq]
      have hrew : (S : ℝ) * ((atVal : ℝ) / S) ^ 2 = ((Nat.mul atVal atVal : ℕ) : ℝ) / (S : ℝ) := by
        change _ = ((atVal * atVal : ℕ) : ℝ) / (S : ℝ); push_cast; field_simp [Sr_pos.ne']
      rw [hrew]
      have he := nat_div_err1_b (a := Nat.mul atVal atVal) S_pos
      rw [abs_of_nonneg he.1]; exact_mod_cast he.2
    have ht3 : InBall (((tS : ℝ) / S) ^ 3) (ballMul (false, Nat.div (Nat.mul atVal atVal) S, 1) (negT, atVal, 0)) := by
      rw [show ((tS : ℝ) / S) ^ 3 = ((tS : ℝ) / S) ^ 2 * ((tS : ℝ) / S) by ring]
      exact InBall_mul ht2 ht1
    have ht4 : InBall (((tS : ℝ) / S) ^ 4) (ballMul (false, Nat.div (Nat.mul atVal atVal) S, 1) (false, Nat.div (Nat.mul atVal atVal) S, 1)) := by
      rw [show ((tS : ℝ) / S) ^ 4 = ((tS : ℝ) / S) ^ 2 * ((tS : ℝ) / S) ^ 2 by ring]
      exact InBall_mul ht2 ht2
    have hhkF : InBall ((1 / 2 : ℝ) * Real.log ((atVal : ℝ) / S) - 3 / 4)
        (ballBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1) := by
      apply InBall_biasedDiv (by decide)
      · have hfl : ((Nat.div lg.1 2 : ℕ) : ℝ) ≤ (lg.1 : ℝ) / 2 := nat_div_floor_b
        rw [Nat.cast_one, one_mul, hB34]; linarith
      · have hcl : (lg.2 : ℝ) / 2 ≤ ((Nat.div (Nat.add lg.2 1) 2 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (show lg.2 ≤ ((lg.2 + 1) / 2) * 2 by omega)
        rw [Nat.cast_one, one_mul, hB34]; linarith
    have hldF : InBall ((1 / 6 : ℝ) * Real.log ((atVal : ℝ) / S) - 11 / 36)
        (ballBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36) := by
      apply InBall_biasedDiv (by decide)
      · change ((6 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLD6]; linarith
      · change _ ≤ ((6 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLD6]; linarith
    have hlkF : InBall ((1 / 24 : ℝ) * Real.log ((atVal : ℝ) / S) - 25 / 288)
        (ballBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288) := by
      apply InBall_biasedDiv (by decide)
      · change ((12 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLK12]; linarith
      · change _ ≤ ((12 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLK12]; linarith
    have habsEq : |(tS : ℝ) / S| = (atVal : ℝ) / S := by
      rw [htEq]; cases negT <;> simp [abs_of_nonneg ha0]
    refine ⟨?_, ?_, ?_⟩
    · convert InBall_mul ht2 hhkF using 1
      unfold Trace86.Hk; rw [habsEq]; ring
    · convert InBall_mul ht3 hldF using 1
      unfold Trace86.Ld; rw [← habsEq, Real.log_abs]; ring
    · convert InBall_mul ht4 hlkF using 1
      unfold Trace86.Lk; rw [habsEq]; ring
  unfold evalSegTripletBall; dsimp only
  cases tS with
  | ofNat v =>
    dsimp only at hlg hcore ⊢
    cases hv : Nat.beq v 0 with
    | true =>
      have hv0 : v = 0 := Nat.eq_of_beq_eq_true hv; subst hv0
      simp [Trace86.Hk, Trace86.Ld, Trace86.Lk, InBall_zero]
    | false =>
      dsimp only
      have hvPos : 0 < v := Nat.pos_of_ne_zero (fun hc => by subst hc; cases hv)
      have hne : (Int.ofNat v) ≠ 0 := by intro hc; cases hc; cases hv
      obtain ⟨hL1, hL2⟩ := hlg hne
      have ha0 : 0 ≤ (v : ℝ) / S := by positivity
      exact hcore false v hvPos (by simp)
        (by simpa [Int.ofNat_eq_natCast, abs_of_nonneg ha0] using hL1)
        (by simpa [Int.ofNat_eq_natCast, abs_of_nonneg ha0] using hL2)
  | negSucc v =>
    dsimp only at hlg hcore ⊢
    have hne : Int.negSucc v ≠ 0 := by intro hc; cases hc
    obtain ⟨hL1, hL2⟩ := hlg hne
    have hbz : Nat.beq (Nat.add v 1) 0 = false := rfl
    rw [hbz]; dsimp only
    have ha0 : 0 ≤ ((Nat.add v 1 : ℕ) : ℝ) / S := by positivity
    have htEq : ((Int.negSucc v : Int) : ℝ) / S = -(((Nat.add v 1 : ℕ) : ℝ) / S) := by
      simp only [Int.cast_negSucc, Nat.add_eq]; ring
    exact hcore true (Nat.add v 1) (Nat.succ_pos v) (by simpa only [↓reduceIte] using htEq)
      (by rw [htEq, abs_neg, abs_of_nonneg ha0] at hL1; exact hL1)
      (by rw [htEq, abs_neg, abs_of_nonneg ha0] at hL2; exact hL2)

private lemma seg_log_helper {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N)
    (hne : Int.sub (getKnot i) (getKnot j) ≠ 0) :
    let lg := logDivBiased (Int.sub (getKnot i) (getKnot j)).natAbs S
    (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| ∧
    (S : ℝ) * Real.log |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) := by
  have habPos : 0 < (Int.sub (getKnot i) (getKnot j)).natAbs := Int.natAbs_pos.mpr hne
  have hbi := hD.2.2.2.2.2.1 i hi; have hbj := hD.2.2.2.2.2.1 j hj
  have hbi1 : (0 : Int) ≤ getKnot i := hbi.1; have hbi2 : getKnot i ≤ 8 * (S : Int) := hbi.2
  have hbj1 : (0 : Int) ≤ getKnot j := hbj.1; have hbj2 : getKnot j ≤ 8 * (S : Int) := hbj.2
  have hlt1 : (Int.sub (getKnot i) (getKnot j)).natAbs < S * 2 ^ 128 := by
    have h1 : (Int.sub (getKnot i) (getKnot j)).natAbs ≤ 8 * S := by change (getKnot i - getKnot j).natAbs ≤ 8 * S; omega
    have h16 : 8 < 2 ^ 128 := by decide
    nlinarith [S_pos]
  have hlt2 : S ≤ (Int.sub (getKnot i) (getKnot j)).natAbs * 2 ^ 128 := by
    have hS2 : S ≤ 2 ^ 128 := by decide
    exact hS2.trans (Nat.le_mul_of_pos_left _ habPos)
  have hlg := AuxCommon.logDivBiased_sound habPos S_pos hlt1 hlt2
  have habs : |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| = ((Int.sub (getKnot i) (getKnot j)).natAbs : ℝ) / S := by
    rw [abs_div, abs_of_pos Sr_pos]; congr 1
    cases Int.sub (getKnot i) (getKnot j) with
    | ofNat n => simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    | negSucc n =>
      rw [Int.cast_negSucc, abs_neg]; change |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ)
      exact abs_of_nonneg (Nat.cast_nonneg _)
  rw [habs]; exact hlg

theorem evalSegAdjBall_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 : ℕ} (hk1 : k1 < N) (hk2 : k1 + 1 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G (k1 + 1) y) * pwPiece e G k1 x)
      (evalSegAdjBall getKnot getHeight getSlope k1) := by
  unfold evalSegAdjBall; dsimp only
  have ⟨he, _, _, _, heqK, _, hGiv, hSiv⟩ := hD
  rw [integral_log_pwPiece_pair (he k1 hk1) (he (k1 + 1) hk2)]
  have hsubEq : ∀ i j : ℕ, i ≤ N → j ≤ N → e i - e j = ((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S := by
    intro i j hi hj; rw [heqK i hi, heqK j hj, ← sub_div]
    change _ = ((getKnot i - getKnot j : Int) : ℝ) / S; push_cast; rfl
  have htr : ∀ (i j : ℕ) (lg : Nat × Nat), i ≤ N → j ≤ N →
      (Int.sub (getKnot i) (getKnot j) ≠ 0 → lg = logDivBiased (Int.sub (getKnot i) (getKnot j)).natAbs S) →
      let r := evalSegTripletBall (Int.sub (getKnot i) (getKnot j)) lg
      InBall (Hk (e i - e j)) r.1 ∧ InBall (Ld (e i - e j)) r.2.1 ∧ InBall (Lk (e i - e j)) r.2.2 := by
    intro i j lg hi hj hlgEq; rw [hsubEq i j hi hj]
    exact evalSegTripletBall_sound (tS := Int.sub (getKnot i) (getKnot j)) (lg := lg)
      (fun hne => by rw [hlgEq hne]; exact seg_log_helper hD i j hi hj hne)
  set taA := Int.sub (getKnot k1) (getKnot (Nat.add k1 1))
  set tbB := Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add (Nat.add k1 1) 1))
  set taB := Int.sub (getKnot k1) (getKnot (Nat.add (Nat.add k1 1) 1))
  set lgaA := match Nat.beq taA.natAbs 0 with | true => (0, 0) | false => logDivBiased taA.natAbs S
  set lgbB := match Nat.beq tbB.natAbs 0 with
    | true => (0, 0)
    | false => match Nat.beq tbB.natAbs taA.natAbs with | true => lgaA | false => logDivBiased tbB.natAbs S
  set lgaB := match Nat.beq taB.natAbs 0 with
    | true => (0, 0)
    | false => match Nat.beq taB.natAbs taA.natAbs with
      | true => lgaA
      | false => match Nat.beq taB.natAbs tbB.natAbs with | true => lgbB | false => logDivBiased taB.natAbs S
  have h2 := htr k1 (k1 + 1) lgaA hk1.le hk2.le (fun hne => by
    have hnz : Nat.beq taA.natAbs 0 = false := by
      cases h : Nat.beq taA.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
    dsimp only [lgaA]; rw [hnz])
  have h3 := htr (k1 + 1) (k1 + 2) lgbB hk1 hk2 (fun hne => by
    have hnz : Nat.beq tbB.natAbs 0 = false := by
      cases h : Nat.beq tbB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
    dsimp only [lgbB]; rw [hnz]; dsimp only
    cases hc1 : Nat.beq tbB.natAbs taA.natAbs with
    | true => have heq1 := Nat.eq_of_beq_eq_true hc1; dsimp only [lgaA]; rw [← heq1, hnz]
    | false => rfl)
  have h4 := htr k1 (k1 + 2) lgaB hk1.le hk2 (fun hne => by
    have hnz : Nat.beq taB.natAbs 0 = false := by
      cases h : Nat.beq taB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
    dsimp only [lgaB]; rw [hnz]; dsimp only
    cases hc1 : Nat.beq taB.natAbs taA.natAbs with
    | true => have heq1 := Nat.eq_of_beq_eq_true hc1; dsimp only [lgaA]; rw [← heq1, hnz]
    | false =>
      cases hc2 : Nat.beq taB.natAbs tbB.natAbs with
      | true =>
        have heq2 := Nat.eq_of_beq_eq_true hc2; dsimp only [lgbB]; rw [← heq2, hnz]; dsimp only
        cases hc3 : Nat.beq taB.natAbs taA.natAbs with | true => rw [hc1] at hc3; cases hc3 | false => rfl
      | false => rfl)
  have hu1 := InBall_of_InIv (hGiv k1 hk1.le); have hv1 := InBall_of_InIv (hGiv (k1 + 1) hk1)
  have hv2 := InBall_of_InIv (hGiv (k1 + 2) hk2); have hm1 := InBall_of_InIv (hSiv k1 hk1)
  have hm2 := InBall_of_InIv (hSiv (k1 + 1) hk2)
  have hiHda := InBall_sub (InBall_mul hm1 h2.2.1) (InBall_mul hu1 h2.1)
  have hiHka := InBall_sub (InBall_mul hm1 h2.2.2) (InBall_mul hu1 h2.2.1)
  have hiHdb := InBall_sub (InBall_sub (InBall_mul hv1 h3.1) (InBall_mul hm1 h3.2.1)) (InBall_sub (InBall_mul hu1 h4.1) (InBall_mul hm1 h4.2.1))
  have hiHkb := InBall_sub (InBall_sub (InBall_mul hv1 h3.2.1) (InBall_mul hm1 h3.2.2)) (InBall_sub (InBall_mul hu1 h4.2.1) (InBall_mul hm1 h4.2.2))
  have hfin := InIv_of_InBall (InBall_add (InBall_sub (InBall_mul hv1 hiHda) (InBall_mul hv2 hiHdb)) (InBall_mul hm2 (InBall_sub hiHka hiHkb)))
  convert hfin using 1
  · have hHk0 : Hk 0 = 0 := by unfold Hk; norm_num
    have hLd0 : Ld 0 = 0 := by unfold Ld; norm_num
    have hLk0 : Lk 0 = 0 := by unfold Lk; norm_num
    simp only [sub_self, hHk0, hLd0, hLk0]; ring
  · rfl

theorem evalSegPairBall_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 k2 : ℕ} (hk1 : k1 < N) (hk2 : k2 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x)
      (evalSegPairBall getKnot getHeight getSlope k1 k2) := by
  unfold evalSegPairBall
  cases heq : Nat.beq k1 k2 with
  | true =>
    dsimp only; have hkEq : k1 = k2 := Nat.eq_of_beq_eq_true heq; subst hkEq
    cases hopt : evalSegSelfNat (getKnot k1) (getKnot (Nat.add k1 1)) (getHeight k1) (getHeight (Nat.add k1 1)) with
    | none => exact evalSegPairFast_sound hD hk1 hk1
    | some r =>
      exact evalSegSelfNat_sound (hD.1 k1 hk1) (hD.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.1 (k1 + 1) hk1)
        (hD.2.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.2.1 (k1 + 1) hk1)
        (hD.2.2.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.2.2.1 (k1 + 1) hk1) hopt
  | false =>
    dsimp only
    have ⟨he, _, _, _, heqK, _, hGiv, hSiv⟩ := hD
    rw [integral_log_pwPiece_pair (he k1 hk1) (he k2 hk2)]
    have hsubEq : ∀ i j : ℕ, i ≤ N → j ≤ N → e i - e j = ((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S := by
      intro i j hi hj; rw [heqK i hi, heqK j hj, ← sub_div]
      change _ = ((getKnot i - getKnot j : Int) : ℝ) / S; push_cast; rfl
    have htr : ∀ (i j : ℕ) (lg : Nat × Nat), i ≤ N → j ≤ N →
        (Int.sub (getKnot i) (getKnot j) ≠ 0 → lg = logDivBiased (Int.sub (getKnot i) (getKnot j)).natAbs S) →
        let r := evalSegTripletBall (Int.sub (getKnot i) (getKnot j)) lg
        InBall (Hk (e i - e j)) r.1 ∧ InBall (Ld (e i - e j)) r.2.1 ∧ InBall (Lk (e i - e j)) r.2.2 := by
      intro i j lg hi hj hlgEq; rw [hsubEq i j hi hj]
      exact evalSegTripletBall_sound (fun hne => by rw [hlgEq hne]; exact seg_log_helper hD i j hi hj hne)
    set tbA := Int.sub (getKnot (Nat.add k1 1)) (getKnot k2)
    set taA := Int.sub (getKnot k1) (getKnot k2)
    set tbB := Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add k2 1))
    set taB := Int.sub (getKnot k1) (getKnot (Nat.add k2 1))
    set lgbA := match Nat.beq tbA.natAbs 0 with | true => (0, 0) | false => logDivBiased tbA.natAbs S
    set lgaA := match Nat.beq taA.natAbs 0 with | true => (0, 0) | false => logDivBiased taA.natAbs S
    set lgbB := match Nat.beq tbB.natAbs 0 with
      | true => (0, 0)
      | false => match Nat.beq tbB.natAbs tbA.natAbs with
        | true => lgbA
        | false => match Nat.beq tbB.natAbs taA.natAbs with | true => lgaA | false => logDivBiased tbB.natAbs S
    set lgaB := match Nat.beq taB.natAbs 0 with
      | true => (0, 0)
      | false => match Nat.beq taB.natAbs tbA.natAbs with
        | true => lgbA
        | false => match Nat.beq taB.natAbs taA.natAbs with
          | true => lgaA
          | false => match Nat.beq taB.natAbs tbB.natAbs with | true => lgbB | false => logDivBiased taB.natAbs S
    have h1 := htr (k1 + 1) k2 lgbA hk1 hk2.le (fun hne => by
      have hnz : Nat.beq tbA.natAbs 0 = false := by
        cases h : Nat.beq tbA.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgbA]; rw [hnz])
    have h2 := htr k1 k2 lgaA hk1.le hk2.le (fun hne => by
      have hnz : Nat.beq taA.natAbs 0 = false := by
        cases h : Nat.beq taA.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgaA]; rw [hnz])
    have h3 := htr (k1 + 1) (k2 + 1) lgbB hk1 hk2 (fun hne => by
      have hnz : Nat.beq tbB.natAbs 0 = false := by
        cases h : Nat.beq tbB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgbB]; rw [hnz]; dsimp only
      cases hc1 : Nat.beq tbB.natAbs tbA.natAbs with
      | true => have heq1 := Nat.eq_of_beq_eq_true hc1; dsimp only [lgbA]; rw [← heq1, hnz]
      | false =>
        cases hc2 : Nat.beq tbB.natAbs taA.natAbs with
        | true => have heq2 := Nat.eq_of_beq_eq_true hc2; dsimp only [lgaA]; rw [← heq2, hnz]
        | false => rfl)
    have h4 := htr k1 (k2 + 1) lgaB hk1.le hk2 (fun hne => by
      have hnz : Nat.beq taB.natAbs 0 = false := by
        cases h : Nat.beq taB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgaB]; rw [hnz]; dsimp only
      cases hc1 : Nat.beq taB.natAbs tbA.natAbs with
      | true => have heq1 := Nat.eq_of_beq_eq_true hc1; dsimp only [lgbA]; rw [← heq1, hnz]
      | false =>
        cases hc2 : Nat.beq taB.natAbs taA.natAbs with
        | true => have heq2 := Nat.eq_of_beq_eq_true hc2; dsimp only [lgaA]; rw [← heq2, hnz]
        | false =>
          cases hc3 : Nat.beq taB.natAbs tbB.natAbs with
          | true =>
            have heq3 := Nat.eq_of_beq_eq_true hc3; dsimp only [lgbB]; rw [← heq3, hnz]; dsimp only
            cases hc4 : Nat.beq taB.natAbs tbA.natAbs with
            | true => rw [hc1] at hc4; cases hc4
            | false =>
              cases hc5 : Nat.beq taB.natAbs taA.natAbs with
              | true => rw [hc2] at hc5; cases hc5
              | false => rfl
          | false => rfl)
    have hu1 := InBall_of_InIv (hGiv k1 hk1.le); have hv1 := InBall_of_InIv (hGiv (k1 + 1) hk1)
    have hm1 := InBall_of_InIv (hSiv k1 hk1); have hu2 := InBall_of_InIv (hGiv k2 hk2.le)
    have hv2 := InBall_of_InIv (hGiv (k2 + 1) hk2); have hm2 := InBall_of_InIv (hSiv k2 hk2)
    have hiHda := InBall_sub (InBall_sub (InBall_mul hv1 h1.1) (InBall_mul hm1 h1.2.1)) (InBall_sub (InBall_mul hu1 h2.1) (InBall_mul hm1 h2.2.1))
    have hiHka := InBall_sub (InBall_sub (InBall_mul hv1 h1.2.1) (InBall_mul hm1 h1.2.2)) (InBall_sub (InBall_mul hu1 h2.2.1) (InBall_mul hm1 h2.2.2))
    have hiHdb := InBall_sub (InBall_sub (InBall_mul hv1 h3.1) (InBall_mul hm1 h3.2.1)) (InBall_sub (InBall_mul hu1 h4.1) (InBall_mul hm1 h4.2.1))
    have hiHkb := InBall_sub (InBall_sub (InBall_mul hv1 h3.2.1) (InBall_mul hm1 h3.2.2)) (InBall_sub (InBall_mul hu1 h4.2.1) (InBall_mul hm1 h4.2.2))
    exact InIv_of_InBall (InBall_add (InBall_sub (InBall_mul hu2 hiHda) (InBall_mul hv2 hiHdb)) (InBall_mul hm2 (InBall_sub hiHka hiHkb)))

theorem evalSegPairFast3_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 k2 : ℕ} (hk1 : k1 < N) (hk2 : k2 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x)
      (evalSegPairFast3 getKnot getHeight getSlope k1 k2) := by
  unfold evalSegPairFast3
  cases h : Nat.beq k2 (Nat.add k1 1) with
  | true =>
    have heq : k2 = k1 + 1 := Nat.eq_of_beq_eq_true h
    rw [heq]; exact evalSegAdjBall_sound hD hk1 (heq ▸ hk2)
  | false => exact evalSegPairBall_sound hD hk1 hk2

theorem blockNormMoment_abs_le_w {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {A : NodeData} (hA : NodeValid N e G A) (r : ℕ) :
    |blockNormMoment e G A.1 A.2.1 ((A.2.2.1 : ℝ) / S) ((A.2.2.2.1 : ℝ) / S) r| ≤
      (A.2.2.2.2.1 : ℝ) / S := by
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hAlo, hAhi, hAhPos, hAmL, hAmR, _, _, hAw, _⟩ := hA
  set mA : ℝ := (A.2.2.1 : ℝ) / S; set hA_r : ℝ := (A.2.2.2.1 : ℝ) / S
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hpiece : ∀ k ∈ Finset.Ico A.1 A.2.1,
      |∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k x| ≤ ∫ x, pwPiece e G k x := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkN : k < N := lt_of_lt_of_le hk'.2 hAhi
    have hpw : ∀ x, 0 ≤ pwPiece e G k x := fun x => pwPiece_nonneg (hG k hkN.le) (hG (k + 1) hkN) x
    have hint : Integrable (fun x => ((x - mA) / hA_r) ^ r * pwPiece e G k x) := by
      have hmul : (fun x => ((x - mA) / hA_r) ^ r * pwPiece e G k x) =
          Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x => ((x - mA) / hA_r) ^ r * pwAff e G k x) := by
        funext x; unfold pwPiece pwAff
        by_cases hy : e k ≤ x ∧ x < e (k + 1)
        · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
        · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
      rw [hmul]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((((continuous_id.sub continuous_const).div_const hA_r).pow r |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (integrable_pwPiece e G k) fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hpw x)]
    by_cases hx : pwPiece e G k x = 0
    · rw [hx, mul_zero]
    · have hmem : e k ≤ x ∧ x < e (k + 1) := by by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
      have hlo_e := nodes_mono he hk'.1 hkN.le
      have hhi_e := nodes_mono he hk'.2 hAhi
      have hu : |(x - mA) / hA_r| ≤ 1 := by
        rw [abs_div, abs_of_pos hhA_pos, div_le_one hhA_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (hpw x) (pow_le_one₀ (abs_nonneg _) hu)
  have hsum : |blockNormMoment e G A.1 A.2.1 mA hA_r r| ≤ ∑ k ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k x :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpiece)
  exact hsum.trans ((le_div_iff₀ Sr_pos).mpr (by linarith))

private theorem log_abs_sub_norm_taylor_even {mA hA mB hB u v : ℝ}
    (hhA : 0 ≤ hA) (hhB : 0 ≤ hB) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hd : mA - mB ≠ 0) (hρ1 : (hA + hB) / |mA - mB| < 1) (m P : ℕ) (h2m : 2 * m ≤ P + 1) :
    let d := mA - mB
    let α := hA / d
    let β := -hB / d
    let ρ := (hA + hB) / |d|
    |Real.log |(mA + hA * u) - (mB + hB * v)| -
      (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r))| ≤
      (ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))) * (α * u + β * v) ^ (2 * m) := by
  intro d α β ρ
  set z := α * u + β * v
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hz_le : |z| ≤ ρ := by
    have h1 : |α * u| ≤ hA / |d| := by
      dsimp [α]; rw [abs_mul, abs_div, abs_of_nonneg hhA]; exact mul_le_of_le_one_right (div_nonneg hhA hd_pos.le) hu
    have h2 : |β * v| ≤ hB / |d| := by
      dsimp [β]; rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hhB]; exact mul_le_of_le_one_right (div_nonneg hhB hd_pos.le) hv
    calc |z| ≤ |α * u| + |β * v| := abs_add_le _ _
      _ ≤ hA / |d| + hB / |d| := add_le_add h1 h2
      _ = ρ := by dsimp [ρ]; rw [add_div]
  have h1z_pos : 0 < 1 + z := by linarith [(abs_le.mp hz_le).1]
  have hfac : (mA + hA * u) - (mB + hB * v) = d * (1 + z) := by
    dsimp [z, α, β, d]; field_simp [hd]; ring
  have hlog : Real.log |(mA + hA * u) - (mB + hB * v)| = Real.log |d| + Real.log (1 + z) := by
    rw [hfac, abs_mul, abs_of_pos h1z_pos, Real.log_mul hd_pos.ne' h1z_pos.ne']
  have hsum_eq : ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) =
      ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbin : z ^ (k + 1) = ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) := by
      dsimp [z]; rw [add_pow]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbin]; ring
  rw [hlog, hsum_eq,
      show Real.log |d| + Real.log (1 + z) -
          (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        Real.log (1 + z) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) by ring]
  have htb := log_one_add_taylor_bound (abs_nonneg z) (lt_of_le_of_lt hz_le hρ1) le_rfl P
  refine htb.trans ?_
  have hze : 0 ≤ z ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg z) m
  have hpow_le : |z| ^ (P + 1) ≤ ρ ^ (P + 1 - 2 * m) * z ^ (2 * m) := by
    have h1 : |z| ^ (P + 1) = |z| ^ (P + 1 - 2 * m) * z ^ (2 * m) := by
      have hev : |z| ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rw [← hev, ← pow_add, Nat.sub_add_cancel h2m]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz_le _) hze
  have h1r : 0 < 1 - ρ := by linarith
  have h1z : 1 - ρ ≤ 1 - |z| := by linarith
  have hPpos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos P)
  rw [← mul_div_right_comm]
  exact div_le_div₀ (mul_nonneg (pow_nonneg (le_trans (abs_nonneg z) hz_le) _) hze)
    hpow_le (mul_pos hPpos h1r) (mul_le_mul_of_nonneg_left h1z hPpos.le)

theorem evalM2LEnergy_analytic_err_even (m P : ℕ) (h2m : 2 * m ≤ P + 1)
    {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {A B : NodeData} (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hsep : (A.2.2.2.1 + B.2.2.2.1).natAbs < (A.2.2.1 - B.2.2.1).natAbs) :
    let mA : ℝ := (A.2.2.1 : ℝ) / (S : ℝ)
    let hA_r : ℝ := (A.2.2.2.1 : ℝ) / (S : ℝ)
    let mB : ℝ := (B.2.2.1 : ℝ) / (S : ℝ)
    let hB_r : ℝ := (B.2.2.2.1 : ℝ) / (S : ℝ)
    let d : ℝ := mA - mB
    let α : ℝ := hA_r / d
    let β : ℝ := -hB_r / d
    let ρ : ℝ := (hA_r + hB_r) / |d|
    let T : ℝ := blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
             (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))
    |blockEnergy e G A.1 A.2.1 B.1 B.2.1 - T| ≤
      (ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))) *
        ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((|α| ^ r * |blockNormMoment e G A.1 A.2.1 mA hA_r r|) *
           (|β| ^ (2 * m - r) * |blockNormMoment e G B.1 B.2.1 mB hB_r (2 * m - r)|)) := by
  intro mA hA_r mB hB_r d α β ρ T
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hAlo, hAhi, hAhPos, hAmL, hAmR, _, _, _, _⟩ := hA
  obtain ⟨hBlo, hBhi, hBhPos, hBmL, hBmR, _, _, _, _⟩ := hB
  have hadPos : 0 < (A.2.2.1 - B.2.2.1).natAbs := by omega
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hhB_pos : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / (S : ℝ) := by dsimp [d, mA, mB]; push_cast; ring
  have hd_abs : |d| = ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  have hd_ne : d ≠ 0 := by
    intro h0; have : |d| = 0 := by rw [h0, abs_zero]
    rw [hd_abs] at this
    have : (0 : ℝ) < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hadPos) Sr_pos
    linarith
  have hρ1 : ρ < 1 := by
    have hnat_sum : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) = A.2.2.2.1 + B.2.2.2.1 := by omega
    have hgtR : (A.2.2.2.1 : ℝ) + B.2.2.2.1 < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
      have hZ : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by exact_mod_cast hsep
      rw [hnat_sum] at hZ
      have hR : ((A.2.2.2.1 + B.2.2.2.1 : Int) : ℝ) < (((A.2.2.1 - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rwa [Int.cast_natCast, Int.cast_add] at hR
    dsimp [ρ, hA_r, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_one (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    exact hgtR
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  set C : ℝ := ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))
  have hC0 : 0 ≤ C := div_nonneg (pow_nonneg hρ0 _) (mul_nonneg (by positivity) (by linarith))
  set Ptay : ℝ → ℝ → ℝ := fun x y => Real.log |d| +
    ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
        (α * ((x - mA) / hA_r)) ^ r * (β * ((y - mB) / hB_r)) ^ (k + 1 - r)
  set Qm : ℝ → ℝ → ℝ := fun x y =>
    (α * ((x - mA) / hA_r) + β * ((y - mB) / hB_r)) ^ (2 * m)
  have mul_pw : ∀ (f : ℝ → ℝ) (k : ℕ),
      (fun y => f y * pwPiece e G k y) = Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y => f y * pwAff e G k y) := by
    intro f k; funext y; unfold pwPiece pwAff
    by_cases hy : e k ≤ y ∧ y < e (k + 1)
    · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
  have hpi : ∀ (m0 h0 : ℝ) (k n : ℕ), Integrable (fun z => ((z - m0) / h0) ^ n * pwPiece e G k z) := fun m0 h0 k n => by
    rw [mul_pw]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      ((((continuous_id.sub continuous_const).div_const h0).pow n |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hpair_diff : ∀ k1 ∈ Finset.Ico A.1 A.2.1, ∀ k2 ∈ Finset.Ico B.1 B.2.1,
      |(∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
        (∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x)| ≤
        C * ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    intro k1 hk1 k2 hk2
    have hk1' := Finset.mem_Ico.mp hk1; have hk2' := Finset.mem_Ico.mp hk2
    have hk1N : k1 < N := lt_of_lt_of_le hk1'.2 hAhi; have hk2N : k2 < N := lt_of_lt_of_le hk2'.2 hBhi
    have hpw1 : ∀ x, 0 ≤ pwPiece e G k1 x := fun x => pwPiece_nonneg (hG k1 hk1N.le) (hG (k1 + 1) hk1N) x
    have hpw2 : ∀ y, 0 ≤ pwPiece e G k2 y := fun y => pwPiece_nonneg (hG k2 hk2N.le) (hG (k2 + 1) hk2N) y
    have hpoint : ∀ x y, pwPiece e G k1 x ≠ 0 → pwPiece e G k2 y ≠ 0 →
        |Real.log |x - y| - Ptay x y| ≤ C * Qm x y := by
      intro x y hx hy
      have hmem1 : e k1 ≤ x ∧ x < e (k1 + 1) := by by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
      have hmem2 : e k2 ≤ y ∧ y < e (k2 + 1) := by by_contra hc; apply hy; unfold pwPiece; rw [ite_eq_right hc]
      have hu : |(x - mA) / hA_r| ≤ 1 := by
        have := nodes_mono he hk1'.1 hk1N.le; have := nodes_mono he hk1'.2 hAhi
        rw [abs_div, abs_of_pos hhA_pos, div_le_one hhA_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      have hv : |(y - mB) / hB_r| ≤ 1 := by
        have := nodes_mono he hk2'.1 hk2N.le; have := nodes_mono he hk2'.2 hBhi
        rw [abs_div, abs_of_pos hhB_pos, div_le_one hhB_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      have h1 := log_abs_sub_norm_taylor_even (mA := mA) (mB := mB) hhA_pos.le hhB_pos.le hu hv hd_ne hρ1 m P h2m
      have hx_eq : mA + hA_r * ((x - mA) / hA_r) = x := by field_simp [hhA_pos.ne']; ring
      have hy_eq : mB + hB_r * ((y - mB) / hB_r) = y := by field_simp [hhB_pos.ne']; ring
      rw [hx_eq, hy_eq] at h1; exact h1
    have hint_inner_log : ∀ x, Integrable (fun y => Real.log |x - y| * pwPiece e G k2 y) := fun x => by
      have hfun : (fun y => Real.log |x - y| * pwPiece e G k2 y) = fun y => Real.log (y - x) * pwPiece e G k2 y := by
        funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
      rw [hfun, mul_pwPiece_eq_indicator]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (he k2 hk2N).le).mp
          ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff e G k2).continuousOn))
    have hint_inner_P : ∀ x, Integrable (fun y => Ptay x y * pwPiece e G k2 y) := fun x => by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun y => Ptay x y) by dsimp [Ptay]; fun_prop).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hint_inner_Q : ∀ x, Integrable (fun y => (C * Qm x y) * pwPiece e G k2 y) := fun x => by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun y => C * Qm x y) by dsimp [Qm]; fun_prop).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hinner_diff : ∀ x, pwPiece e G k1 x ≠ 0 →
        |(∫ y, Real.log |x - y| * pwPiece e G k2 y) - (∫ y, Ptay x y * pwPiece e G k2 y)| ≤
          ∫ y, (C * Qm x y) * pwPiece e G k2 y := by
      intro x hx
      rw [← integral_sub (hint_inner_log x) (hint_inner_P x), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono ((hint_inner_log x).sub (hint_inner_P x)).norm (hint_inner_Q x) fun y => ?_)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw2 y)]
      by_cases hy : pwPiece e G k2 y = 0
      · rw [hy, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hpoint x y hx hy) (hpw2 y)
    have hint_outer_log : Integrable (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      have hfun : (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
            G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x) +
            slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x) := by
        funext x; rw [integral_log_mul_pwPiece (he k2 hk2N) x]; ring
      rw [hfun]
      have hHd : ∀ c, Integrable (fun x => Hd (x - c) * pwPiece e G k1 x) := fun c => by
        rw [mul_pwPiece_eq_indicator]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          (((continuous_Hd.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      have hHk : ∀ c, Integrable (fun x => Hk (x - c) * pwPiece e G k1 x) := fun c => by
        rw [mul_pwPiece_eq_indicator]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          (((continuous_Hk.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      exact (((hHd _).const_mul _).sub ((hHd _).const_mul _)).add (((hHk _).sub (hHk _)).const_mul _)
    have hinner_P_eq : ∀ x, ∫ y, Ptay x y * pwPiece e G k2 y =
        Real.log |d| * (∫ y, pwPiece e G k2 y) +
        ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
          ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
            ((x - mA) / hA_r) ^ r := by
      intro x
      have hrw : (fun y => Ptay x y * pwPiece e G k2 y) =
          fun y => Real.log |d| * pwPiece e G k2 y +
            ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                α ^ r * β ^ (k + 1 - r) * ((x - mA) / hA_r) ^ r) *
                (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
        funext y; dsimp [Ptay]; rw [add_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
      rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    have hinner_Q_eq : ∀ x, ∫ y, Qm x y * pwPiece e G k2 y =
        ∑ r ∈ Finset.range (2 * m + 1),
          (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
            ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) *
            ((x - mA) / hA_r) ^ r := by
      intro x
      have hrw : (fun y => Qm x y * pwPiece e G k2 y) =
          fun y => ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) * ((x - mA) / hA_r) ^ r) *
              (((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) := by
        funext y; dsimp [Qm]; rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
      rw [hrw, integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    have hint_outer_P : Integrable (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun x => ∫ y, Ptay x y * pwPiece e G k2 y) by simp_rw [hinner_P_eq]; fun_prop).mul
          (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hint_outer_Q : Integrable (fun x => (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun x => ∫ y, Qm x y * pwPiece e G k2 y) by simp_rw [hinner_Q_eq]; fun_prop).mul
          (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← integral_sub hint_outer_log hint_outer_P, ← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_outer_log.sub hint_outer_P).norm (hint_outer_Q.const_mul C) fun x => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw1 x)]
    have hcq : C * ((∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
        (∫ y, (C * Qm x y) * pwPiece e G k2 y) * pwPiece e G k1 x := by
      have : (fun y => (C * Qm x y) * pwPiece e G k2 y) = fun y => C * (Qm x y * pwPiece e G k2 y) := by funext y; ring
      rw [this, integral_const_mul]; ring
    rw [hcq]
    by_cases hx : pwPiece e G k1 x = 0
    · rw [hx, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hinner_diff x hx) (hpw1 x)
  have hQ_sum : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
      ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x =
      ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
        ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
         (β ^ (2 * m - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (2 * m - r))) := by
    have hpairQ : ∀ k1 k2, ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x =
        ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
           (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y)) := by
      intro k1 k2
      have hinner : ∀ x, ∫ y, Qm x y * pwPiece e G k2 y =
          ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
              ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) * ((x - mA) / hA_r) ^ r := by
        intro x
        have hrw : (fun y => Qm x y * pwPiece e G k2 y) =
            fun y => ∑ r ∈ Finset.range (2 * m + 1),
              (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) * ((x - mA) / hA_r) ^ r) *
                (((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) := by
          funext y; dsimp [Qm]; rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
        rw [hrw, integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      have houter : (fun x => (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
              ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) *
              (((x - mA) / hA_r) ^ r * pwPiece e G k1 x) := by
        funext x; rw [hinner x, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [houter, integral_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    simp_rw [hpairQ]
    trans ∑ r ∈ Finset.range (2 * m + 1), ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
        ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
           (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y))
    · trans ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ r ∈ Finset.range (2 * m + 1), ∑ k2 ∈ Finset.Ico B.1 B.2.1,
          ((Nat.choose (2 * m) r : ℕ) : ℝ) *
            ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
             (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y))
      · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold blockNormMoment
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.mul_sum]
  have hT_eq : T = ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
      ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    have hpair : ∀ k1 k2, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x =
        (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) * Real.log |d| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
             (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
      intro k1 k2
      have hinner : ∀ x, ∫ y, Ptay x y * pwPiece e G k2 y =
          Real.log |d| * (∫ y, pwPiece e G k2 y) +
          ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
            ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
              ((x - mA) / hA_r) ^ r := by
        intro x
        have hrw : (fun y => Ptay x y * pwPiece e G k2 y) =
            fun y => Real.log |d| * pwPiece e G k2 y +
              ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
                ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                  α ^ r * β ^ (k + 1 - r) * ((x - mA) / hA_r) ^ r) *
                  (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
          funext y; dsimp [Ptay]; rw [add_mul, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
        rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
            (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _),
          integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      have houter : (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => (Real.log |d| * ∫ y, pwPiece e G k2 y) * pwPiece e G k1 x +
            ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
                (((x - mA) / hA_r) ^ r * pwPiece e G k1 x) := by
        funext x; rw [hinner x, add_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [houter, integral_add ((integrable_pwPiece e G k1).const_mul _)
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    simp_rw [hpair]; simp only [Finset.sum_add_distrib]; dsimp only [T]; congr 1
    · unfold blockNormMoment; simp only [pow_zero, one_mul]
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.sum_mul]
    · trans ∑ k ∈ Finset.range P, ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
          (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
               (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        have hmid : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
              ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) =
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
              ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum]
        rw [hmid, ← Finset.mul_sum]; congr 1
        trans ∑ r ∈ Finset.range (k + 2), ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
            ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
               (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
        · refine Finset.sum_congr rfl fun r _ => ?_
          unfold blockNormMoment; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.mul_sum]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
  rw [hT_eq]; unfold blockEnergy; rw [← Finset.sum_sub_distrib]
  have h1 : |∑ k1 ∈ Finset.Ico A.1 A.2.1,
      ((∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
       (∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x))| ≤
      C * ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
        ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k1 hk1 => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k2 hk2 => hpair_diff k1 hk1 k2 hk2)
  refine h1.trans ?_
  rw [hQ_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]

theorem ivAbsHiNat_spec {v : ℝ} {x : Iv} (hx : InIv v x) :
    (S : ℝ) * |v| ≤ (ivAbsHiNat x : ℝ) := by
  rcases x with ⟨a, b⟩; rcases hx with ⟨h1, h2⟩
  unfold ivAbsHiNat; dsimp only
  have ha : -(a.natAbs : ℝ) ≤ (a : ℝ) := by
    have : -(a.natAbs : Int) ≤ a := by omega
    exact_mod_cast this
  have hb : (b : ℝ) ≤ (b.natAbs : ℝ) := by
    have hZ : b ≤ (b.natAbs : Int) := by omega
    have hR := Int.cast_le (R := ℝ).mpr hZ
    simpa [Int.cast_natCast] using hR
  have habs : (S : ℝ) * |v| ≤ max (a.natAbs : ℝ) (b.natAbs : ℝ) := by
    rw [← abs_of_pos Sr_pos, ← abs_mul, abs_le]
    exact ⟨by linarith [le_max_left (a.natAbs : ℝ) (b.natAbs : ℝ)],
           by linarith [le_max_right (a.natAbs : ℝ) (b.natAbs : ℝ)]⟩
  cases hc : Nat.ble a.natAbs b.natAbs with
  | true =>
    have hle : (a.natAbs : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.ble_eq.mp hc
    rwa [max_eq_right hle] at habs
  | false =>
    have hgt : (b.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
      have : b.natAbs ≤ a.natAbs := by by_contra h; rw [Nat.ble_eq.mpr (by omega)] at hc; cases hc
      exact_mod_cast this
    rwa [max_eq_left hgt] at habs

theorem ivWidthNat_spec {v : ℝ} {x : Iv} (hx : InIv v x) :
    0 ≤ (S : ℝ) * v - (x.1 : ℝ) ∧ (S : ℝ) * v - (x.1 : ℝ) ≤ (ivWidthNat x : ℝ) := by
  rcases x with ⟨a, b⟩; rcases hx with ⟨h1, h2⟩
  have hab : a ≤ b := by
    have hR : (a : ℝ) ≤ (b : ℝ) := h1.trans h2
    exact_mod_cast hR
  have hZ : ((ivWidthNat (a, b) : ℕ) : Int) = b - a := by
    unfold ivWidthNat
    cases a with
    | ofNat a1 => cases b with
      | ofNat b1 =>
        have hle : a1 ≤ b1 := Int.ofNat_le.mp hab
        change ((b1 - a1 : ℕ) : Int) = (b1 : Int) - (a1 : Int); omega
      | negSucc b1 =>
        have : (a1 : Int) ≤ -((b1 : Int) + 1) := hab
        omega
    | negSucc a1 => cases b with
      | ofNat b1 =>
        change (((a1 + 1) + b1 : ℕ) : Int) = (b1 : Int) - Int.negSucc a1
        rw [Int.negSucc_eq]; omega
      | negSucc b1 =>
        have hle : b1 ≤ a1 := by
          have : -((a1 : Int) + 1) ≤ -((b1 : Int) + 1) := hab
          omega
        change ((a1 - b1 : ℕ) : Int) = Int.negSucc b1 - Int.negSucc a1
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
  have hcast : (ivWidthNat (a, b) : ℝ) = (b : ℝ) - (a : ℝ) := by
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    simpa [Int.cast_natCast, Int.cast_sub] using hR
  rw [hcast]; exact ⟨by linarith, by linarith⟩

theorem maxNat_le_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat; cases h : Nat.ble a b with
  | true => exact Nat.ble_eq.mp h | false => exact le_rfl

theorem maxNat_le_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat; cases h : Nat.ble a b with
  | true => exact le_rfl
  | false => dsimp only; by_contra hc; have ht : Nat.ble a b = true := Nat.ble_eq.mpr (show a ≤ b by omega); rw [ht] at h; cases h

private lemma nat_div_floor_r3 {a b : ℕ} : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · change ((a / 0 : ℕ) : ℝ) ≤ _; simp
  · change ((a / b : ℕ) : ℝ) ≤ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have h : a / b * b ≤ a := Nat.div_mul_le_self a b
    exact_mod_cast h

private lemma nat_div_ceil_r3 {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at hdm
    omega
  change (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * (b : ℝ)
  exact_mod_cast h1

theorem mulCeilS_spec {x y : ℝ} {nx ny : Nat} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : (S : ℝ) * x ≤ (nx : ℝ)) (hy : (S : ℝ) * y ≤ (ny : ℝ)) :
    (S : ℝ) * (x * y) ≤ (mulCeilS nx ny : ℝ) := by
  unfold mulCeilS
  have hmul : (S : ℝ) * (S : ℝ) * (x * y) ≤ ((Nat.mul nx ny : ℕ) : ℝ) := by
    have h1 := mul_le_mul hx hy (mul_nonneg Sr_pos.le hy0) (le_trans (mul_nonneg Sr_pos.le hx0) hx)
    change _ ≤ ((nx * ny : ℕ) : ℝ); push_cast; linarith
  have hdiv : (S : ℝ) * (x * y) ≤ ((Nat.mul nx ny : ℕ) : ℝ) / (S : ℝ) :=
    (le_div_iff₀ Sr_pos).mpr (by linarith)
  exact hdiv.trans (by
    have h := nat_div_ceil_r3 (a := Nat.mul nx ny) S_pos
    have hSm : Sm1 = Nat.sub S 1 := rfl
    rw [show Nat.add Sm1 (Nat.mul nx ny) = Nat.add (Nat.mul nx ny) Sm1 from Nat.add_comm _ _, hSm]; exact h)

theorem mulFloorS_pow_step {t : ℝ} {a1 ar : Nat} {k : Nat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha1_le : (a1 : ℝ) ≤ (S : ℝ) * t) (ha1_err : (S : ℝ) * t - (a1 : ℝ) ≤ 1)
    (har_le : (ar : ℝ) ≤ (S : ℝ) * t ^ k) (har_err : (S : ℝ) * t ^ k - (ar : ℝ) ≤ (2 * k : ℝ)) :
    ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (S : ℝ) * t ^ (k + 1) ∧
    (S : ℝ) * t ^ (k + 1) - ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (2 * (k + 1) : ℝ) := by
  unfold mulFloorS
  have hfl : ((Nat.div (Nat.mul ar a1) S : ℕ) : ℝ) ≤ ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) := nat_div_floor_r3
  have hmod : ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) - ((Nat.div (Nat.mul ar a1) S : ℕ) : ℝ) ≤ 1 := by
    change ((ar * a1 : ℕ) : ℝ) / (S : ℝ) - ((ar * a1 / S : ℕ) : ℝ) ≤ 1
    have hdm := Nat.div_add_mod (ar * a1) S
    have hlt := Nat.mod_lt (ar * a1) S_pos
    have hR : ((ar * a1 : ℕ) : ℝ) = (S : ℝ) * ((ar * a1 / S : ℕ) : ℝ) +
        ((ar * a1 % S : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hmR : ((ar * a1 % S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlt.le
    have hsub : ((ar * a1 : ℕ) : ℝ) / (S : ℝ) - ((ar * a1 / S : ℕ) : ℝ) =
        ((ar * a1 % S : ℕ) : ℝ) / (S : ℝ) := by
      rw [hR]; field_simp [Sr_pos.ne']; ring
    rw [hsub, div_le_one Sr_pos]; exact hmR
  have ha1_leS : (a1 : ℝ) ≤ (S : ℝ) := ha1_le.trans (by nlinarith [Sr_pos])
  have htk_le1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
  have hprod_le : ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) ≤ (S : ℝ) * t ^ (k + 1) := by
    rw [div_le_iff₀ Sr_pos, pow_succ]
    have h1 := mul_le_mul har_le ha1_le (Nat.cast_nonneg _) (mul_nonneg Sr_pos.le (pow_nonneg ht0 _))
    change ((ar * a1 : ℕ) : ℝ) ≤ _; push_cast; linarith
  have hprod_err : (S : ℝ) * t ^ (k + 1) - ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) ≤ (2 * k : ℝ) + 1 := by
    have hid : (S : ℝ) * t ^ (k + 1) - ((ar : ℝ) * (a1 : ℝ)) / (S : ℝ) =
        t ^ k * ((S : ℝ) * t - (a1 : ℝ)) + ((a1 : ℝ) / (S : ℝ)) * ((S : ℝ) * t ^ k - (ar : ℝ)) := by
      rw [pow_succ]; field_simp [Sr_pos.ne']; ring
    have hcast : ((Nat.mul ar a1 : ℕ) : ℝ) = (ar : ℝ) * (a1 : ℝ) := by change ((ar * a1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hcast, hid]
    have hterm1 : t ^ k * ((S : ℝ) * t - (a1 : ℝ)) ≤ 1 := by
      nlinarith [pow_nonneg ht0 k, htk_le1, ha1_err, ha1_le]
    have hterm2 : ((a1 : ℝ) / (S : ℝ)) * ((S : ℝ) * t ^ k - (ar : ℝ)) ≤ (2 * k : ℝ) := by
      have ha1_d : (a1 : ℝ) / (S : ℝ) ≤ 1 := (div_le_one Sr_pos).mpr ha1_leS
      have ha1_0 : 0 ≤ (a1 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
      nlinarith [har_le, har_err]
    linarith
  exact ⟨hfl.trans hprod_le, by linarith⟩

theorem energyTailFromVar_spec {vR rR ρ : ℝ} {vN rp rhoHi P : Nat}
    (hv0 : 0 ≤ vR) (hr0 : 0 ≤ rR) (hρ1 : ρ < 1)
    (hv : (S : ℝ) * vR ≤ (vN : ℝ)) (hr : (S : ℝ) * rR ≤ (rp : ℝ))
    (hρ : (S : ℝ) * ρ ≤ (rhoHi : ℝ)) (hρLt : rhoHi < S) :
    (S : ℝ) * (vR * (rR / (((P + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤ (energyTailFromVar vN rp rhoHi P : ℝ) := by
  unfold energyTailFromVar
  have hvr := mulCeilS_spec hv0 hr0 hv hr
  have hsubPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have hdenPos : 0 < Nat.mul (Nat.add P 1) (Nat.sub S rhoHi) := Nat.mul_pos (Nat.succ_pos _) hsubPos
  have hsubR : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hρLt.le]
  have hdenLe : ((Nat.mul (Nat.add P 1) (Nat.sub S rhoHi) : ℕ) : ℝ) ≤ ((P + 1 : ℕ) : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change (((P + 1) * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; push_cast; rw [hsubR]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hceil := nat_div_ceil_r3 (a := Nat.mul S (mulCeilS vN rp)) hdenPos
  refine le_trans ?_ hceil
  have hPpos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos P)
  have h1r : 0 < 1 - ρ := by linarith
  have hnumEq : (S : ℝ) * (vR * (rR / (((P + 1 : ℕ) : ℝ) * (1 - ρ)))) =
      ((S : ℝ) * ((S : ℝ) * (vR * rR))) / (((P + 1 : ℕ) : ℝ) * ((S : ℝ) * (1 - ρ))) := by
    field_simp [Sr_pos.ne', hPpos.ne', h1r.ne']
  rw [hnumEq]
  have hnumLe : (S : ℝ) * ((S : ℝ) * (vR * rR)) ≤ ((Nat.mul S (mulCeilS vN rp) : ℕ) : ℝ) := by
    change _ ≤ ((S * mulCeilS vN rp : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_left hvr Sr_pos.le
  exact div_le_div₀ (by positivity) hnumLe (Nat.cast_pos.mpr hdenPos) hdenLe

theorem mkScaled1Int_err {t M : ℝ} {mIv : Iv} {ar r : Nat} {neg : Bool}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hM1 : |M| ≤ 1) (hMiv : InIv M mIv)
    (har_le : (ar : ℝ) ≤ (S : ℝ) * t ^ r) (har_err : (S : ℝ) * t ^ r - (ar : ℝ) ≤ (2 * r : ℝ)) :
    let sgn : ℝ := if neg then -1 else 1
    |(S : ℝ) * (sgn * t ^ r * M) - (mkScaled1Int mIv.1 ar neg : ℝ)| ≤
      (ivWidthNat mIv : ℝ) + (2 * r : ℝ) + 1 := by
  intro sgn
  have hw := ivWidthNat_spec hMiv
  have har0 : 0 ≤ (ar : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
  have har1 : (ar : ℝ) / (S : ℝ) ≤ 1 := (div_le_one Sr_pos).mpr (har_le.trans (by nlinarith [pow_le_one₀ (n := r) ht0 ht1, Sr_pos]))
  have hdiv := intDivPos_err (Int.mul mIv.1 (Int.ofNat ar)) S_pos
  have hposErr : |(S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)| ≤
      (ivWidthNat mIv : ℝ) + (2 * r : ℝ) + 1 := by
    have hsplit : (S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) =
        ((S : ℝ) * t ^ r - (ar : ℝ)) * M + ((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)) +
        (((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) / (S : ℝ) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)) := by
      have hcast : ((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) = (mIv.1 : ℝ) * (ar : ℝ) := by
        change ((mIv.1 * (ar : Int) : Int) : ℝ) = _; push_cast; rfl
      rw [hcast]; field_simp [Sr_pos.ne']; ring
    rw [hsplit]
    have t1 := abs_add_le (((S : ℝ) * t ^ r - (ar : ℝ)) * M + ((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)))
      (((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) / (S : ℝ) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ))
    have t2 := abs_add_le (((S : ℝ) * t ^ r - (ar : ℝ)) * M) (((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)))
    have hb1 : |((S : ℝ) * t ^ r - (ar : ℝ)) * M| ≤ (2 * r : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hM1).trans har_err
    have hb2 : |((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ))| ≤ (ivWidthNat mIv : ℝ) := by
      rw [abs_mul, abs_of_nonneg har0, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left hw.1 har1).trans hw.2
    linarith
  unfold mkScaled1Int
  cases neg with
  | false => simpa [sgn] using hposErr
  | true =>
    have hnegC : ((Int.neg (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S) : Int) : ℝ) =
        -(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) := by
      change ((-(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S) : Int) : ℝ) = _; push_cast; rfl
    dsimp only [sgn]; simp only [↓reduceIte, hnegC]
    have heq : (S : ℝ) * (-1 * t ^ r * M) - -(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) =
        -((S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)) := by ring
    rw [heq, abs_neg]; exact hposErr

theorem energy1Int_perturb_bound (P CP : Nat)
    (hCP : ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) ≤ (CP : ℝ))
    {X Y : ℕ → ℝ} {cA cB : ℕ → Int} {eA eB : Nat}
    (heAB : Nat.mul eA eB ≤ S)
    (hX1 : ∀ r ≤ P, |X r| ≤ 1) (hY1 : ∀ s ≤ P, |Y s| ≤ 1)
    (hXe : ∀ r ≤ P, |(S : ℝ) * X r - (cA r : ℝ)| ≤ (eA : ℝ))
    (hYe : ∀ s ≤ P, |(S : ℝ) * Y s - (cB s : ℝ)| ≤ (eB : ℝ)) :
    |(S : ℝ) * (∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
      (S : ℝ) * (∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))| ≤
      ((Nat.mul CP (Nat.add (Nat.add eA eB) 1) : ℕ) : ℝ) := by
  have hterm : ∀ r ≤ P, ∀ s ≤ P,
      |(S : ℝ) * (X r * Y s - ((cA r : ℝ) / S) * ((cB s : ℝ) / S))| ≤ (eA : ℝ) + (eB : ℝ) + 1 := by
    intro r hr s hs
    have hid : (S : ℝ) * (X r * Y s - ((cA r : ℝ) / S) * ((cB s : ℝ) / S)) =
        ((S : ℝ) * X r - (cA r : ℝ)) * Y s + X r * ((S : ℝ) * Y s - (cB s : ℝ)) -
        (((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ) := by
      field_simp [Sr_pos.ne']; ring
    rw [hid]
    have t1 := abs_sub (((S : ℝ) * X r - (cA r : ℝ)) * Y s + X r * ((S : ℝ) * Y s - (cB s : ℝ)))
      ((((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ))
    have t2 := abs_add_le (((S : ℝ) * X r - (cA r : ℝ)) * Y s) (X r * ((S : ℝ) * Y s - (cB s : ℝ)))
    have hb1 : |((S : ℝ) * X r - (cA r : ℝ)) * Y s| ≤ (eA : ℝ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hY1 s hs)).trans (hXe r hr)
    have hb2 : |X r * ((S : ℝ) * Y s - (cB s : ℝ))| ≤ (eB : ℝ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hX1 r hr)).trans (hYe s hs)
    have hb3 : |(((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos Sr_pos, abs_mul, div_le_one Sr_pos]
      have hprod := mul_le_mul (hXe r hr) (hYe s hs) (abs_nonneg _) (Nat.cast_nonneg _)
      have hleS : (eA : ℝ) * (eB : ℝ) ≤ (S : ℝ) := by exact_mod_cast heAB
      linarith
    linarith
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ k ∈ Finset.range P,
      |(S : ℝ) * (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))))| ≤
      ((eA : ℝ) + (eB : ℝ) + 1) * ((2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hkP : k < P := Finset.mem_range.mp hk
    have hrew : (S : ℝ) * (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))) =
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((S : ℝ) * (X r * Y (k + 1 - r) - ((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (S : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))]
    have hsum : |∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
        ((S : ℝ) * (X r * Y (k + 1 - r) - ((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))| ≤
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((eA : ℝ) + (eB : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hr' : r < k + 2 := Finset.mem_range.mp hr
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (k + 1) r))]
      exact mul_le_mul_of_nonneg_left (hterm r (by omega) (k + 1 - r) (by omega)) (Nat.cast_nonneg _)
    have hbin : ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((eA : ℝ) + (eB : ℝ) + 1) =
        ((eA : ℝ) + (eB : ℝ) + 1) * (2 : ℝ) ^ (k + 1) := by
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      have hnat := Nat.sum_range_choose (k + 1)
      exact_mod_cast hnat
    rw [hbin] at hsum
    have := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) (k + 1)))
    calc _ ≤ 1 / ((k + 1 : ℕ) : ℝ) * (((eA : ℝ) + (eB : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) := this
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  have hbij : ∑ k ∈ Finset.range P, (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hk; omega
    · intro k1 _ k2 _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hbij]
  have hmul := mul_le_mul_of_nonneg_left hCP (by positivity : (0 : ℝ) ≤ (eA : ℝ) + (eB : ℝ) + 1)
  have hcast : ((Nat.mul CP (Nat.add (Nat.add eA eB) 1) : ℕ) : ℝ) = ((eA : ℝ) + (eB : ℝ) + 1) * (CP : ℝ) := by
    change ((CP * ((eA + eB) + 1) : ℕ) : ℝ) = _; push_cast; ring
  rw [hcast]; exact hmul

private lemma int_negOfNat_cast (n : Nat) : ((Int.negOfNat n : Int) : ℝ) = -(n : ℝ) := by
  cases n <;> simp [Int.negOfNat]

private lemma finishEnergy_natAcc_sound {lg1 lg2 aLo aHi bLo bHi : Nat} {L mA0R mB0R : ℝ}
    (hlg1 : (lg1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * L)
    (hlg2 : (S : ℝ) * L ≤ (lg2 : ℝ) - (LOG_BIAS : ℝ))
    (hmA0 : InIv mA0R (Int.ofNat aLo, Int.ofNat aHi))
    (hmB0 : InIv mB0R (Int.ofNat bLo, Int.ofNat bHi)) :
    let abLo := Nat.div (Nat.mul aLo bLo) S
    let abHi := Nat.div (Nat.add (Nat.mul aHi bHi) Sm1) S
    let accLo : Int :=
      match Nat.ble LOG_BIAS lg1 with
      | true => Int.ofNat (Nat.div (Nat.mul (Nat.sub lg1 LOG_BIAS) abLo) S)
      | false => Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.sub LOG_BIAS lg1) abHi) Sm1) S)
    let accHi : Int :=
      match Nat.ble LOG_BIAS lg2 with
      | true => Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.sub lg2 LOG_BIAS) abHi) Sm1) S)
      | false => Int.negOfNat (Nat.div (Nat.mul (Nat.sub LOG_BIAS lg2) abLo) S)
    (accLo : ℝ) ≤ (S : ℝ) * (L * (mA0R * mB0R)) ∧ (S : ℝ) * (L * (mA0R * mB0R)) ≤ (accHi : ℝ) := by
  intro abLo abHi accLo accHi
  have haLo : (aLo : ℝ) ≤ (S : ℝ) * mA0R := by simpa using hmA0.1
  have haHi : (S : ℝ) * mA0R ≤ (aHi : ℝ) := by simpa using hmA0.2
  have hbLo : (bLo : ℝ) ≤ (S : ℝ) * mB0R := by simpa using hmB0.1
  have hbHi : (S : ℝ) * mB0R ≤ (bHi : ℝ) := by simpa using hmB0.2
  have hmA_nn : 0 ≤ mA0R := by nlinarith [Nat.cast_nonneg (α := ℝ) aLo, Sr_pos]
  have hmB_nn : 0 ≤ mB0R := by nlinarith [Nat.cast_nonneg (α := ℝ) bLo, Sr_pos]
  set P : ℝ := mA0R * mB0R
  have hP_nn : 0 ≤ P := mul_nonneg hmA_nn hmB_nn
  have hSP_nn : 0 ≤ (S : ℝ) * P := mul_nonneg Sr_pos.le hP_nn
  have habLo : (abLo : ℝ) ≤ (S : ℝ) * P := by
    have hf : (abLo : ℝ) ≤ ((Nat.mul aLo bLo : ℕ) : ℝ) / (S : ℝ) := nat_div_floor_r3
    refine hf.trans ((div_le_iff₀ Sr_pos).mpr ?_)
    have hmul := mul_le_mul haLo hbLo (Nat.cast_nonneg _) (mul_nonneg Sr_pos.le hmA_nn)
    change ((aLo * bLo : ℕ) : ℝ) ≤ _; push_cast; dsimp [P]; linarith
  have habHi : (S : ℝ) * P ≤ (abHi : ℝ) := by
    have hSm : Sm1 = Nat.sub S 1 := rfl
    have hc : ((Nat.mul aHi bHi : ℕ) : ℝ) / (S : ℝ) ≤ (abHi : ℝ) := by
      dsimp [abHi]; rw [hSm]; exact nat_div_ceil_r3 S_pos
    refine le_trans ?_ hc
    rw [le_div_iff₀ Sr_pos]
    have hmul := mul_le_mul haHi hbHi (mul_nonneg Sr_pos.le hmB_nn) (Nat.cast_nonneg _)
    change _ ≤ ((aHi * bHi : ℕ) : ℝ); push_cast; dsimp [P]; linarith
  have hSm : Sm1 = Nat.sub S 1 := rfl
  constructor
  · dsimp [accLo]
    cases hb1 : Nat.ble LOG_BIAS lg1 with
    | true =>
      dsimp only
      have hle : LOG_BIAS ≤ lg1 := Nat.ble_eq.mp hb1
      have hsubR : ((Nat.sub lg1 LOG_BIAS : ℕ) : ℝ) = (lg1 : ℝ) - (LOG_BIAS : ℝ) := by
        change ((lg1 - LOG_BIAS : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]
      change ((Nat.div (Nat.mul (Nat.sub lg1 LOG_BIAS) abLo) S : ℕ) : ℝ) ≤ _
      refine (nat_div_floor_r3 (a := Nat.mul (Nat.sub lg1 LOG_BIAS) abLo) (b := S)).trans ?_
      rw [div_le_iff₀ Sr_pos]
      change ((Nat.sub lg1 LOG_BIAS * abLo : ℕ) : ℝ) ≤ _; push_cast; rw [hsubR]
      have hmul := mul_le_mul hlg1 habLo (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub lg1 LOG_BIAS), hsubR])
      linarith
    | false =>
      dsimp only
      have hlt : lg1 < LOG_BIAS := by by_contra h; rw [Nat.ble_eq.mpr (by omega)] at hb1; cases hb1
      have hsubR : ((Nat.sub LOG_BIAS lg1 : ℕ) : ℝ) = (LOG_BIAS : ℝ) - (lg1 : ℝ) := by
        change ((LOG_BIAS - lg1 : ℕ) : ℝ) = _; rw [Nat.cast_sub hlt.le]
      rw [int_negOfNat_cast]
      have hc : ((Nat.mul (Nat.sub LOG_BIAS lg1) abHi : ℕ) : ℝ) / (S : ℝ) ≤
          ((Nat.div (Nat.add (Nat.mul (Nat.sub LOG_BIAS lg1) abHi) Sm1) S : ℕ) : ℝ) := by
        rw [hSm]; exact nat_div_ceil_r3 S_pos
      have h1 : -(S : ℝ) * (L * P) ≤ ((Nat.mul (Nat.sub LOG_BIAS lg1) abHi : ℕ) : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ Sr_pos]
        change _ ≤ ((Nat.sub LOG_BIAS lg1 * abHi : ℕ) : ℝ); push_cast; rw [hsubR]
        have hstep1 : -((S : ℝ) * L) * ((S : ℝ) * P) ≤ ((LOG_BIAS : ℝ) - (lg1 : ℝ)) * ((S : ℝ) * P) :=
          mul_le_mul_of_nonneg_right (by linarith) hSP_nn
        have hstep2 : ((LOG_BIAS : ℝ) - (lg1 : ℝ)) * ((S : ℝ) * P) ≤ ((LOG_BIAS : ℝ) - (lg1 : ℝ)) * (abHi : ℝ) :=
          mul_le_mul_of_nonneg_left habHi (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub LOG_BIAS lg1), hsubR])
        linarith
      change -((Nat.div (Nat.add (Nat.mul (Nat.sub LOG_BIAS lg1) abHi) Sm1) S : ℕ) : ℝ) ≤ (S : ℝ) * (L * P)
      linarith
  · dsimp [accHi]
    cases hb2 : Nat.ble LOG_BIAS lg2 with
    | true =>
      dsimp only
      have hle : LOG_BIAS ≤ lg2 := Nat.ble_eq.mp hb2
      have hsubR : ((Nat.sub lg2 LOG_BIAS : ℕ) : ℝ) = (lg2 : ℝ) - (LOG_BIAS : ℝ) := by
        change ((lg2 - LOG_BIAS : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]
      change _ ≤ ((Nat.div (Nat.add (Nat.mul (Nat.sub lg2 LOG_BIAS) abHi) Sm1) S : ℕ) : ℝ)
      have hc : ((Nat.mul (Nat.sub lg2 LOG_BIAS) abHi : ℕ) : ℝ) / (S : ℝ) ≤
          ((Nat.div (Nat.add (Nat.mul (Nat.sub lg2 LOG_BIAS) abHi) Sm1) S : ℕ) : ℝ) := by
        rw [hSm]; exact nat_div_ceil_r3 S_pos
      refine le_trans ?_ hc
      rw [le_div_iff₀ Sr_pos]
      change _ ≤ ((Nat.sub lg2 LOG_BIAS * abHi : ℕ) : ℝ); push_cast; rw [hsubR]
      have hstep1 : ((S : ℝ) * L) * ((S : ℝ) * P) ≤ ((lg2 : ℝ) - (LOG_BIAS : ℝ)) * ((S : ℝ) * P) :=
        mul_le_mul_of_nonneg_right hlg2 hSP_nn
      have hstep2 : ((lg2 : ℝ) - (LOG_BIAS : ℝ)) * ((S : ℝ) * P) ≤ ((lg2 : ℝ) - (LOG_BIAS : ℝ)) * (abHi : ℝ) :=
        mul_le_mul_of_nonneg_left habHi (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub lg2 LOG_BIAS), hsubR])
      linarith
    | false =>
      dsimp only
      have hlt : lg2 < LOG_BIAS := by by_contra h; rw [Nat.ble_eq.mpr (by omega)] at hb2; cases hb2
      have hsubR : ((Nat.sub LOG_BIAS lg2 : ℕ) : ℝ) = (LOG_BIAS : ℝ) - (lg2 : ℝ) := by
        change ((LOG_BIAS - lg2 : ℕ) : ℝ) = _; rw [Nat.cast_sub hlt.le]
      rw [int_negOfNat_cast]
      have hf : ((Nat.div (Nat.mul (Nat.sub LOG_BIAS lg2) abLo) S : ℕ) : ℝ) ≤
          ((Nat.mul (Nat.sub LOG_BIAS lg2) abLo : ℕ) : ℝ) / (S : ℝ) := nat_div_floor_r3
      have h1 : ((Nat.mul (Nat.sub LOG_BIAS lg2) abLo : ℕ) : ℝ) / (S : ℝ) ≤ -(S : ℝ) * (L * P) := by
        rw [div_le_iff₀ Sr_pos]
        change ((Nat.sub LOG_BIAS lg2 * abLo : ℕ) : ℝ) ≤ _; push_cast; rw [hsubR]
        have hstep1 : ((LOG_BIAS : ℝ) - (lg2 : ℝ)) * (abLo : ℝ) ≤ ((LOG_BIAS : ℝ) - (lg2 : ℝ)) * ((S : ℝ) * P) :=
          mul_le_mul_of_nonneg_left habLo (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub LOG_BIAS lg2), hsubR])
        have hstep2 : ((LOG_BIAS : ℝ) - (lg2 : ℝ)) * ((S : ℝ) * P) ≤ -((S : ℝ) * L) * ((S : ℝ) * P) :=
          mul_le_mul_of_nonneg_right (by linarith) hSP_nn
        linarith
      change (S : ℝ) * (L * P) ≤ -((Nat.div (Nat.mul (Nat.sub LOG_BIAS lg2) abLo) S : ℕ) : ℝ)
      linarith

theorem finishEnergy1Int_spec {ad : Nat} {dR mA0R mB0R totVal : ℝ} {mA0 mB0 : Iv} {ser : Int} {totErr : Nat}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128)
    (hdAbs : |dR| = (ad : ℝ) / (S : ℝ))
    (hmA0 : InIv mA0R mA0) (hmB0 : InIv mB0R mB0)
    (hDiff : |(S : ℝ) * (totVal - mA0R * mB0R * Real.log |dR|) - (ser : ℝ)| ≤ (totErr : ℝ)) :
    InIv totVal (finishEnergy1Int ad mA0 mB0 ser totErr) := by
  have hS128 : S ≤ ad * 2 ^ 128 := by
    have h1 : S ≤ 2 ^ 128 := by decide
    exact h1.trans (Nat.le_mul_of_pos_left _ hadPos)
  have hlg := AuxCommon.logDivBiased_sound hadPos S_pos hAdBnd hS128
  have hlogSEq : logS = S := rfl
  rw [hlogSEq] at hlg
  have habs := abs_le.mp hDiff
  have hmulEq : (S : ℝ) * totVal = (S : ℝ) * (Real.log |dR| * (mA0R * mB0R)) +
      (S : ℝ) * (totVal - mA0R * mB0R * Real.log |dR|) := by ring
  unfold finishEnergy1Int
  cases hlgPair : logDivBiased ad S with
  | mk lg1 lg2 =>
    rw [hlgPair] at hlg; dsimp only at hlg
    rw [← hdAbs] at hlg
    have hlgIv : InIv (Real.log |dR|) (Int.sub (Int.ofNat lg1) (Int.ofNat LOG_BIAS),
        Int.sub (Int.ofNat lg2) (Int.ofNat LOG_BIAS)) := by
      rcases hlg with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · change (((lg1 : Int) - (LOG_BIAS : Int) : Int) : ℝ) ≤ _; push_cast; linarith
      · change _ ≤ (((lg2 : Int) - (LOG_BIAS : Int) : Int) : ℝ); push_cast; linarith
    have hfall : InIv totVal
        (Int.sub (Int.add (ivMul (Int.sub (Int.ofNat lg1) (Int.ofNat LOG_BIAS),
            Int.sub (Int.ofNat lg2) (Int.ofNat LOG_BIAS)) (ivMul mA0 mB0)).1 ser) (Int.ofNat totErr),
         Int.add (Int.add (ivMul (Int.sub (Int.ofNat lg1) (Int.ofNat LOG_BIAS),
            Int.sub (Int.ofNat lg2) (Int.ofNat LOG_BIAS)) (ivMul mA0 mB0)).2 ser) (Int.ofNat totErr)) := by
      have hacc0 : InIv (Real.log |dR| * (mA0R * mB0R))
          (ivMul (Int.sub (Int.ofNat lg1) (Int.ofNat LOG_BIAS),
                  Int.sub (Int.ofNat lg2) (Int.ofNat LOG_BIAS)) (ivMul mA0 mB0)) :=
        InIv_mul hlgIv (InIv_mul hmA0 hmB0)
      rcases hacc0 with ⟨ha1, ha2⟩
      refine ⟨?_, ?_⟩
      · change (((_ + ser) - (totErr : Int) : Int) : ℝ) ≤ _; push_cast; linarith
      · change _ ≤ (((_ + ser) + (totErr : Int) : Int) : ℝ); push_cast; linarith
    rcases mA0 with ⟨a1, a2⟩; rcases mB0 with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> try exact hfall
    rename_i aLo aHi bLo bHi
    dsimp only
    have hacc := finishEnergy_natAcc_sound hlg.1 hlg.2 hmA0 hmB0
    rcases hacc with ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · cases h1 : Nat.ble LOG_BIAS lg1 <;> (rw [h1] at ha1; dsimp only at ha1 ⊢; change (((_ + ser) - (totErr : Int) : Int) : ℝ) ≤ _; push_cast; linarith)
    · cases h2 : Nat.ble LOG_BIAS lg2 <;> (rw [h2] at ha2; dsimp only at ha2 ⊢; change _ ≤ (((_ + ser) + (totErr : Int) : Int) : ℝ); push_cast; linarith)

theorem bias0E1Nat_spec {M w : Nat} {l : Int}
    (h0 : (bias0E1Nat M w l).1 = 0) :
    ((bias0E1Nat M w l).2 : Int) = Int.mul (Int.ofNat w) l + (M : Int) ∧
    (bias0E1Nat M w l).2 ≤ Nat.mul 2 M := by
  unfold bias0E1Nat at h0 ⊢
  cases l with
  | ofNat a =>
    dsimp only at h0 ⊢
    have hle : w * a ≤ M := by change w * a - M = 0 at h0; omega
    exact ⟨by change ((M + w * a : ℕ) : Int) = (w : Int) * (a : Int) + (M : Int); push_cast; ring,
           by change M + w * a ≤ 2 * M; omega⟩
  | negSucc a =>
    dsimp only at h0 ⊢
    set k := w * (a + 1)
    have hle : k ≤ M := by change k - M = 0 at h0; omega
    have hsub : ((M - k : ℕ) : Int) = (M : Int) - (k : Int) := by omega
    have hns : (Int.negSucc a : Int) = -((a + 1 : ℕ) : Int) := by omega
    refine ⟨?_, by change M - k ≤ 2 * M; omega⟩
    change ((M - k : ℕ) : Int) = (w : Int) * Int.negSucc a + (M : Int)
    rw [hsub, hns]; dsimp only [k]; push_cast; ring

theorem mkScaled1Int_ofNat (a p : Nat) (neg : Bool) :
    mkScaled1Int (Int.ofNat a) p neg =
      if neg then -((Nat.div (Nat.mul a p) S : ℕ) : Int) else ((Nat.div (Nat.mul a p) S : ℕ) : Int) := by
  unfold mkScaled1Int intDivPos
  cases neg <;> rfl

theorem mkScaled1Int_negSucc (a p : Nat) (neg : Bool) :
    mkScaled1Int (Int.negSucc a) p neg =
      if neg then ((Nat.div (Nat.mul (Nat.add a 1) p) S : ℕ) : Int)
      else -((Nat.div (Nat.mul (Nat.add a 1) p) S : ℕ) : Int) := by
  unfold mkScaled1Int
  have hmul : Int.mul (Int.negSucc a) (Int.ofNat p) = -(((Nat.mul (Nat.add a 1) p : ℕ) : Int)) := by
    have hns : (Int.negSucc a : Int) = -((a + 1 : ℕ) : Int) := by omega
    change (Int.negSucc a : Int) * (p : Int) = -(((a + 1) * p : ℕ) : Int)
    rw [hns]; push_cast; ring
  have hdiv : intDivPos (-(((Nat.mul (Nat.add a 1) p : ℕ) : Int))) S =
      -((Nat.div (Nat.mul (Nat.add a 1) p) S : ℕ) : Int) := by
    set m := Nat.mul (Nat.add a 1) p
    cases m with
    | zero => rfl
    | succ k =>
      have heq : -(((Nat.succ k : ℕ) : Int)) = Int.negSucc k := by omega
      rw [heq]; unfold intDivPos; dsimp only
      have h1 : Nat.add k 1 = Nat.succ k := rfl
      rw [h1]
      cases Nat.div (Nat.succ k) S with
      | zero => rfl
      | succ q => simp only [Int.negOfNat, Int.negSucc_eq]; push_cast; ring
  rw [hmul, hdiv]
  cases neg with
  | false => rfl
  | true => exact neg_neg _

theorem biasScaledE1Nat_spec {M w p : Nat} {neg : Bool} {l : Int}
    (h0 : (biasScaledE1Nat M w p neg l).1 = 0) :
    ((biasScaledE1Nat M w p neg l).2 : Int) = Int.mul (Int.ofNat w) (mkScaled1Int l p neg) + (M : Int) ∧
    (biasScaledE1Nat M w p neg l).2 ≤ Nat.mul 2 M := by
  unfold biasScaledE1Nat at h0 ⊢
  cases l with
  | ofNat a =>
    rw [mkScaled1Int_ofNat]
    cases neg with
    | false =>
      dsimp only at h0 ⊢
      set q := Nat.div (Nat.mul a p) S
      have hle : w * q ≤ M := by change w * q - M = 0 at h0; omega
      exact ⟨by change ((M + w * q : ℕ) : Int) = (w : Int) * (q : Int) + (M : Int); push_cast; ring,
             by change M + w * q ≤ 2 * M; omega⟩
    | true =>
      dsimp only at h0 ⊢
      set q := Nat.div (Nat.mul a p) S; set k := w * q
      have hle : k ≤ M := by change k - M = 0 at h0; omega
      have hsub : ((M - k : ℕ) : Int) = (M : Int) - (k : Int) := by omega
      refine ⟨?_, by change M - k ≤ 2 * M; omega⟩
      change ((M - k : ℕ) : Int) = (w : Int) * (-(q : Int)) + (M : Int)
      rw [hsub]; dsimp only [k]; push_cast; ring
  | negSucc a =>
    rw [mkScaled1Int_negSucc]
    cases neg with
    | false =>
      dsimp only at h0 ⊢
      set q := Nat.div (Nat.mul (Nat.add a 1) p) S; set k := w * q
      have hle : k ≤ M := by change k - M = 0 at h0; omega
      have hsub : ((M - k : ℕ) : Int) = (M : Int) - (k : Int) := by omega
      refine ⟨?_, by change M - k ≤ 2 * M; omega⟩
      change ((M - k : ℕ) : Int) = (w : Int) * (-(q : Int)) + (M : Int)
      rw [hsub]; dsimp only [k]; push_cast; ring
    | true =>
      dsimp only at h0 ⊢
      set q := Nat.div (Nat.mul (Nat.add a 1) p) S
      have hle : w * q ≤ M := by change w * q - M = 0 at h0; omega
      exact ⟨by change ((M + w * q : ℕ) : Int) = (w : Int) * (q : Int) + (M : Int); push_cast; ring,
             by change M + w * q ≤ 2 * M; omega⟩

theorem e1NatStep_eq (M M2k Dk w sA sB : Nat) :
    ((e1NatStep M M2k Dk w sA sB).1 : Int) - ((e1NatStep M M2k Dk w sA sB).2 : Int) =
      e1IntStep M M2k Dk w sA sB := by
  unfold e1NatStep e1IntStep
  set pos := Nat.add w M2k
  set neg := Nat.mul M (Nat.add sA sB)
  have hsum : Int.sub (Int.add (Int.ofNat w) (Int.ofNat M2k)) (Int.ofNat neg) = (pos : Int) - (neg : Int) := by
    change ((w : Int) + (M2k : Int)) - (neg : Int) = ((w + M2k : ℕ) : Int) - (neg : Int); push_cast; rfl
  rw [hsum]
  change ((match Nat.ble neg pos with | true => (Nat.div (Nat.sub pos neg) Dk, 0) | false => (0, Nat.div (Nat.sub neg pos) Dk)).1 : Int) -
         ((match Nat.ble neg pos with | true => (Nat.div (Nat.sub pos neg) Dk, 0) | false => (0, Nat.div (Nat.sub neg pos) Dk)).2 : Int) = _
  cases hb : Nat.ble neg pos with
  | true =>
    dsimp only
    have hle : neg ≤ pos := Nat.ble_eq.mp hb
    have hsub : (pos : Int) - (neg : Int) = Int.ofNat (Nat.sub pos neg) := by
      change (pos : Int) - (neg : Int) = ((pos - neg : ℕ) : Int); omega
    rw [hsub]; unfold intDivPos; dsimp only; exact Int.sub_zero _
  | false =>
    dsimp only
    have hlt : pos < neg := by by_contra h; rw [Nat.ble_eq.mpr (by omega)] at hb; cases hb
    have hsub : (pos : Int) - (neg : Int) = Int.negSucc (Nat.sub (Nat.sub neg pos) 1) := by
      change (pos : Int) - (neg : Int) = Int.negSucc (neg - pos - 1); omega
    rw [hsub]; unfold intDivPos; dsimp only
    have h1 : Nat.add (Nat.sub (Nat.sub neg pos) 1) 1 = Nat.sub neg pos := by
      change (neg - pos - 1) + 1 = neg - pos; omega
    rw [h1]
    cases Nat.div (Nat.sub neg pos) Dk with
    | zero => rfl
    | succ q => simp only [Int.negOfNat, Int.negSucc_eq]; push_cast; ring

theorem biasE1Int_spec {M w : Nat} {c : Int}
    (h0 : (biasE1Int M w c).1 = 0) :
    ((biasE1Int M w c).2 : Int) = Int.mul (Int.ofNat w) c + (M : Int) ∧
    (biasE1Int M w c).2 ≤ Nat.mul 2 M := by
  unfold biasE1Int at h0 ⊢; dsimp only at h0 ⊢
  cases hs : Int.add (Int.mul (Int.ofNat w) c) (Int.ofNat M) with
  | negSucc _ => rw [hs] at h0; cases h0
  | ofNat v =>
    rw [hs] at h0; dsimp only at h0 ⊢
    cases hb : Nat.ble v (Nat.mul 2 M) with
    | false => rw [hb] at h0; cases h0
    | true =>
      rw [hb] at h0; dsimp only
      have hEq : Int.ofNat v = Int.add (Int.mul (Int.ofNat w) c) (Int.ofNat M) := hs.symm
      exact ⟨hEq, Nat.ble_eq.mp hb⟩

theorem e1IntStep_spec {M M2k Dk w sA sB : Nat} {val : Int}
    (hDk : 0 < Dk)
    (hEq : (w : Int) + (M2k : Int) - (M : Int) * ((sA : Int) + (sB : Int)) = val) :
    |(val : ℝ) / (Dk : ℝ) - (e1IntStep M M2k Dk w sA sB : ℝ)| ≤ 1 := by
  unfold e1IntStep
  have hsum : Int.sub (Int.add (Int.ofNat w) (Int.ofNat M2k)) (Int.ofNat (Nat.mul M (Nat.add sA sB))) = val := by
    rw [← hEq]; change ((w : Int) + (M2k : Int)) - ((M * (sA + sB) : ℕ) : Int) = _; push_cast; ring
  rw [hsum]
  exact intDivPos_err val hDk

def snVal (x : Bool × Nat) : Int := if x.1 then -(x.2 : Int) else (x.2 : Int)

theorem snVal_intToSN (x : Int) : snVal (intToSN x) = x := by
  cases x with
  | ofNat a => rfl
  | negSucc a => unfold intToSN snVal; simp only [↓reduceIte, Nat.add_eq]; omega

theorem snVal_mkScaledSN (l : Int) (p : Nat) (neg : Bool) :
    snVal (mkScaledSN l p neg) = mkScaled1Int l p neg := by
  cases l with
  | ofNat a => rw [mkScaled1Int_ofNat]; unfold mkScaledSN snVal; cases neg <;> rfl
  | negSucc a => rw [mkScaled1Int_negSucc]; unfold mkScaledSN snVal; cases neg <;> rfl

theorem addSNProd_val (acc : Nat × Nat) (a b : Bool × Nat) :
    ((addSNProd acc a b).1 : Int) - ((addSNProd acc a b).2 : Int) =
      ((acc.1 : Int) - (acc.2 : Int)) + snVal a * snVal b := by
  rcases acc with ⟨p, n⟩; rcases a with ⟨na, ma⟩; rcases b with ⟨nb, mb⟩
  cases na <;> cases nb <;> (unfold addSNProd snVal; simp; ring)

theorem addSNProdC_val (acc : Nat × Nat) (c : Nat) (a b : Bool × Nat) :
    ((addSNProdC acc c a b).1 : Int) - ((addSNProdC acc c a b).2 : Int) =
      ((acc.1 : Int) - (acc.2 : Int)) + (c : Int) * (snVal a * snVal b) := by
  rcases acc with ⟨p, n⟩; rcases a with ⟨na, ma⟩; rcases b with ⟨nb, mb⟩
  cases na <;> cases nb <;> (unfold addSNProdC snVal; simp; ring)

theorem divPosDiffPN_val (pn : Nat × Nat) (d : Nat) :
    ((divPosDiffPN pn d).1 : Int) - ((divPosDiffPN pn d).2 : Int) =
      intDivPos ((pn.1 : Int) - (pn.2 : Int)) d := by
  rcases pn with ⟨pos, neg⟩; unfold divPosDiffPN; dsimp only
  cases hb : Nat.ble neg pos with
  | true =>
    dsimp only
    have hle : neg ≤ pos := Nat.ble_eq.mp hb
    rw [show (pos : Int) - (neg : Int) = Int.ofNat (Nat.sub pos neg) by change _ = ((pos - neg : ℕ) : Int); omega]
    unfold intDivPos; dsimp only; exact Int.sub_zero _
  | false =>
    dsimp only
    have hlt : pos < neg := by by_contra hc; rw [Nat.ble_eq.mpr (by omega)] at hb; cases hb
    rw [show (pos : Int) - (neg : Int) = Int.negSucc (Nat.sub (Nat.sub neg pos) 1) by change _ = Int.negSucc (neg - pos - 1); omega]
    unfold intDivPos; dsimp only
    rw [show Nat.add (Nat.sub (Nat.sub neg pos) 1) 1 = Nat.sub neg pos by change (neg - pos - 1) + 1 = neg - pos; omega]
    cases Nat.div (Nat.sub neg pos) d with
    | zero => rfl
    | succ q => simp only [Int.negOfNat, Int.negSucc_eq]; push_cast; ring

end Trace86.Fmm

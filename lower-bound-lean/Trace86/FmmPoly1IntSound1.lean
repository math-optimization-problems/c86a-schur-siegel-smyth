module

public import Trace86.FmmPoly1Int
public import Trace86.FmmPanelStep2M2LSound
public import Trace86.FmmPanelSound3
public import Trace86.FmmPolyAbsorbSound2
import Trace86.FmmEnergyStep3Sound2

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

lemma int_natAbs_cast_eq (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_succ, abs_neg, abs_of_pos (by positivity)]

lemma mulCeilSP_le (x y : ℕ) : ((x : ℝ) * (y : ℝ)) / (S : ℝ) ≤ (mulCeilSP x y : ℝ) := by
  have hSm1 : Sm1 + 1 = S := by decide
  have hdm := Nat.div_add_mod (Sm1 + x * y) S
  have hlt := Nat.mod_lt (Sm1 + x * y) S_pos
  have hnat : x * y ≤ mulCeilSP x y * S := by
    change x * y ≤ ((Sm1 + x * y) / S) * S
    rw [Nat.mul_comm] at hdm; omega
  rw [div_le_iff₀ Sr_pos]
  exact_mod_cast hnat

lemma divCeilNat_le {num den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (divCeilNat num den : ℝ) := by
  have hdm := Nat.div_add_mod ((den - 1) + num) den
  have hlt := Nat.mod_lt ((den - 1) + num) hden
  have hnat : num ≤ divCeilNat num den * den := by
    change num ≤ (((den - 1) + num) / den) * den
    rw [Nat.mul_comm] at hdm; omega
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_iff₀ hdR]
  exact_mod_cast hnat

lemma natPowFast_eq (b n : ℕ) : natPowFast b n = b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natPowFast, pow_succ, ih]
    change b * b ^ n = b ^ n * b
    ring

lemma chooseUp_eq (n k : ℕ) : chooseUp n k = Nat.choose n k := by
  induction k with
  | zero => simp [chooseUp]
  | succ k ih =>
    simp only [chooseUp, ih]
    change (Nat.choose n k * (n - k)) / (k + 1) = Nat.choose n (k + 1)
    have h := Nat.choose_succ_right_eq n k
    have hmul : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
      have := h.symm; linarith
    rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

lemma max1Nat_spec (n : ℕ) : 1 ≤ max1Nat n ∧ n ≤ max1Nat n := by
  unfold max1Nat
  cases n with
  | zero => simp
  | succ k => change 1 ≤ k + 1 ∧ k + 1 ≤ k + 1; omega

lemma intDivPos_abs_err (x : ℤ) {d : ℕ} (hd : 0 < d) :
    |(x : ℝ) / (d : ℝ) - (intDivPos x d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  cases x with
  | ofNat n =>
    simp only [intDivPos]
    change |(n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ)| ≤ 1
    have hdm := Nat.div_add_mod n d
    have hlt := Nat.mod_lt n hd
    have h1 : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n d
    have h2 : (n : ℝ) ≤ (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have : n ≤ (n / d + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]; omega
      exact_mod_cast this
    have hd1 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := (le_div_iff₀ hdR).mpr h1
    have hd2 : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).mpr h2
    rw [abs_le]; constructor <;> linarith
  | negSucc n =>
    simp only [intDivPos]
    set q := Nat.div (Nat.add n 1) d
    have hq_def : q = (n + 1) / d := rfl
    have hcast : (Int.negOfNat q : ℝ) = -(q : ℝ) := by
      cases q with
      | zero => simp [Int.negOfNat]
      | succ k => simp [Int.negOfNat]
    rw [hcast, hq_def]
    have hneg : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hneg]
    set a := n + 1
    have hdm := Nat.div_add_mod a d
    have hlt := Nat.mod_lt a hd
    have h1 : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a d
    have h2 : (a : ℝ) ≤ (((a / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have : a ≤ (a / d + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / d) d]; omega
      exact_mod_cast this
    rw [abs_le]
    constructor
    · rw [sub_neg_eq_add, neg_div]
      have : (a : ℝ) / (d : ℝ) ≤ ((a / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).mpr h2
      linarith
    · rw [sub_neg_eq_add, neg_div]
      have : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := (le_div_iff₀ hdR).mpr h1
      linarith

def evalRealHTL : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c0 :: rest, x => rest.foldl (fun acc ci => acc * x + ci) c0

lemma evalRealHTL_map_cast (cs : List ℤ) (x : ℝ) :
    evalRealHTL (cs.map (fun c : ℤ => (c : ℝ))) x = evalHighToLow cs x := by
  cases cs with
  | nil => rfl
  | cons c0 rest =>
    simp only [List.map_cons, evalRealHTL, evalHighToLow]
    have hgen : ∀ (l : List ℤ) (acc : ℝ),
        (l.map (fun c : ℤ => (c : ℝ))).foldl (fun a ci => a * x + ci) acc =
        l.foldl (fun a ci => a * x + (ci : ℝ)) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons c cs ih => intro acc; simp only [List.map_cons, List.foldl_cons]; exact ih _
    exact hgen rest (c0 : ℝ)

private lemma foldl_add_mul (x : ℝ) : ∀ (l : List ℝ) (a b : ℝ),
    l.foldl (fun acc ci => acc * x + ci) (a + b) =
    l.foldl (fun acc ci => acc * x + ci) a + b * x ^ l.length := by
  intro l; induction l with
  | nil => intro a b; simp
  | cons c cs ih =>
    intro a b; simp only [List.foldl_cons, List.length_cons]
    have h1 : (a + b) * x + c = (a * x + c) + b * x := by ring
    rw [h1, ih]; ring

lemma evalRealHTL_cons (c : ℝ) (cs : List ℝ) (x : ℝ) :
    evalRealHTL (c :: cs) x = c * x ^ cs.length + evalRealHTL cs x := by
  cases cs with
  | nil => simp [evalRealHTL]
  | cons c1 rest =>
    simp only [evalRealHTL, List.foldl_cons, List.length_cons]
    rw [add_comm (c * x) c1, foldl_add_mul]; ring

def realHornerGo (m : ℝ) : List ℝ → ℝ → List ℝ → ℝ × List ℝ
  | [], acc, qRev => (acc, qRev.reverse)
  | c :: rest, acc, qRev => realHornerGo m rest (acc * m + c) (acc :: qRev)

def realHorner (m : ℝ) : List ℝ → ℝ × List ℝ
  | [] => (0, [])
  | c0 :: rest => realHornerGo m rest c0 []

private lemma realHornerGo_qRev_append (m : ℝ) :
    ∀ (rest : List ℝ) (acc : ℝ) (qRev : List ℝ),
      let r0 := realHornerGo m rest acc []
      realHornerGo m rest acc qRev = (r0.1, qRev.reverse ++ r0.2) := by
  intro rest; induction rest with
  | nil => intro acc qRev; simp [realHornerGo]
  | cons c cs ih =>
    intro acc qRev
    simp only [realHornerGo]
    rw [ih (acc * m + c) (acc :: qRev), ih (acc * m + c) [acc]]
    simp [List.reverse_cons, List.append_assoc]

lemma realHorner_spec (m x : ℝ) (p : List ℝ) :
    let r := realHorner m p
    r.2.length = p.length - 1 ∧
    evalRealHTL p x = (x - m) * evalRealHTL r.2 x + r.1 := by
  cases p with
  | nil => simp [realHorner, evalRealHTL]
  | cons c0 rest =>
    simp only [realHorner, List.length_cons, Nat.add_sub_cancel]
    have hgo : ∀ (cs : List ℝ) (acc : ℝ),
        let r := realHornerGo m cs acc []
        r.2.length = cs.length ∧
        evalRealHTL (acc :: cs) x = (x - m) * evalRealHTL r.2 x + r.1 := by
      intro cs; induction cs with
      | nil => intro acc; simp [realHornerGo, evalRealHTL]
      | cons c ts ih =>
        intro acc
        dsimp only [realHornerGo]
        rw [realHornerGo_qRev_append m ts (acc * m + c) [acc]]
        obtain ⟨hlen, hid⟩ := ih (acc * m + c)
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          List.length_cons, hlen, true_and]
        rw [evalRealHTL_cons acc (c :: ts) x, evalRealHTL_cons c ts x,
            evalRealHTL_cons acc _ x, hlen]
        rw [evalRealHTL_cons (acc * m + c) ts x] at hid
        rw [List.length_cons, pow_succ]; linarith
    exact hgo rest c0

-- Pascal error propagation through hornerPure.
private lemma hornerPureGo_err {mP : ℤ} {M pPass : ℕ}
    (hM1 : 1 ≤ M) (hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ)) :
    ∀ (rRest : List ℝ) (iRest : List ℤ) (accR : ℝ) (accI : ℤ) (j0 : ℕ)
      (qRevR : List ℝ) (qRevI : List ℤ),
      rRest.length = iRest.length →
      qRevR.length = j0 → qRevI.length = j0 →
      (∀ t < j0, |(S : ℝ) * qRevR.reverse.getD t 0 - (qRevI.reverse.getD t 0 : ℝ)| ≤
        (((Nat.choose (t + (pPass + 1)) (pPass + 1) - 1) * M ^ t : ℕ) : ℝ)) →
      |(S : ℝ) * accR - (accI : ℝ)| ≤
        (((Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ j0 : ℕ) : ℝ) →
      (∀ k < rRest.length, |(S : ℝ) * rRest.getD k 0 - (iRest.getD k 0 : ℝ)| ≤
        (((Nat.choose ((j0 + 1 + k) + pPass) pPass - 1) * M ^ (j0 + 1 + k) : ℕ) : ℝ)) →
      let resR := realHornerGo ((mP : ℝ) / S) rRest accR qRevR
      let resI := hornerPureGo mP iRest accI qRevI
      resR.2.length = resI.2.length ∧
      resI.2.length = j0 + rRest.length ∧
      |(S : ℝ) * resR.1 - (resI.1 : ℝ)| ≤
        (((Nat.choose ((j0 + rRest.length) + (pPass + 1)) (pPass + 1) - 1) * M ^ (j0 + rRest.length) : ℕ) : ℝ) ∧
      (∀ t < resI.2.length, |(S : ℝ) * resR.2.getD t 0 - (resI.2.getD t 0 : ℝ)| ≤
        (((Nat.choose (t + (pPass + 1)) (pPass + 1) - 1) * M ^ t : ℕ) : ℝ)) := by
  intro rRest
  induction rRest with
  | nil =>
    intro iRest accR accI j0 qRevR qRevI hlen hqR hqI hqErr haccErr _
    cases iRest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [realHornerGo, hornerPureGo, List.length_reverse, hqR, hqI, List.length_nil, add_zero, true_and]
      exact ⟨haccErr, hqErr⟩
  | cons cr cs ih =>
    intro iRest accR accI j0 qRevR qRevI hlen hqR hqI hqErr haccErr hrestErr
    cases iRest with
    | nil => simp at hlen
    | cons ci is =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [realHornerGo, hornerPureGo]
      set m := (mP : ℝ) / S
      set nxtR := accR * m + cr
      set nxtI := Int.add (intDivPos (Int.mul accI mP) S) ci
      have hdivErr := intDivPos_abs_err (Int.mul accI mP) S_pos
      have hciErr : |(S : ℝ) * cr - (ci : ℝ)| ≤
          (((Nat.choose ((j0 + 1) + pPass) pPass - 1) * M ^ (j0 + 1) : ℕ) : ℝ) := by
        simpa using hrestErr 0 (Nat.succ_pos _)
      have hnxtErr : |(S : ℝ) * nxtR - (nxtI : ℝ)| ≤
          (((Nat.choose ((j0 + 1) + (pPass + 1)) (pPass + 1) - 1) * M ^ (j0 + 1) : ℕ) : ℝ) := by
        have hrew : (S : ℝ) * nxtR - (nxtI : ℝ) =
            m * ((S : ℝ) * accR - (accI : ℝ)) +
            (((Int.mul accI mP : ℤ) : ℝ) / (S : ℝ) - (intDivPos (Int.mul accI mP) S : ℝ)) +
            ((S : ℝ) * cr - (ci : ℝ)) := by
          change (S : ℝ) * (accR * ((mP : ℝ) / S) + cr) - (((intDivPos (Int.mul accI mP) S + ci : ℤ)) : ℝ) =
            ((mP : ℝ) / S) * ((S : ℝ) * accR - (accI : ℝ)) +
            (((accI * mP : ℤ) : ℝ) / (S : ℝ) - (intDivPos (Int.mul accI mP) S : ℝ)) +
            ((S : ℝ) * cr - (ci : ℝ))
          push_cast; field_simp [Sr_pos.ne']; ring
        rw [hrew]
        have ht1 := abs_add_le (m * ((S : ℝ) * accR - (accI : ℝ)) +
          (((Int.mul accI mP : ℤ) : ℝ) / (S : ℝ) - (intDivPos (Int.mul accI mP) S : ℝ))) ((S : ℝ) * cr - (ci : ℝ))
        have ht2 := abs_add_le (m * ((S : ℝ) * accR - (accI : ℝ)))
          (((Int.mul accI mP : ℤ) : ℝ) / (S : ℝ) - (intDivPos (Int.mul accI mP) S : ℝ))
        have hmul : |m * ((S : ℝ) * accR - (accI : ℝ))| ≤
            (M : ℝ) * (((Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ j0 : ℕ) : ℝ) := by
          rw [abs_mul]; exact mul_le_mul hmBnd haccErr (abs_nonneg _) (by positivity)
        have hpas : 1 + M * ((Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ j0) +
            (Nat.choose ((j0 + 1) + pPass) pPass - 1) * M ^ (j0 + 1) ≤
            (Nat.choose ((j0 + 1) + (pPass + 1)) (pPass + 1) - 1) * M ^ (j0 + 1) := by
          have hc1 : 1 ≤ Nat.choose (j0 + (pPass + 1)) (pPass + 1) :=
            Nat.choose_pos (by omega)
          have hc2 : 1 ≤ Nat.choose ((j0 + 1) + pPass) pPass :=
            Nat.choose_pos (by omega)
          have hpid : Nat.choose ((j0 + 1) + (pPass + 1)) (pPass + 1) =
              Nat.choose ((j0 + 1) + pPass) pPass + Nat.choose ((j0 + 1) + pPass) (pPass + 1) := by
            rw [show (j0 + 1) + (pPass + 1) = ((j0 + 1) + pPass) + 1 by omega]
            exact Nat.choose_succ_succ _ _
          have heqIdx : (j0 + 1) + pPass = j0 + (pPass + 1) := by omega
          rw [heqIdx] at hpid hc2 ⊢
          have hMpow : 1 ≤ M ^ (j0 + 1) := Nat.one_le_pow _ _ hM1
          have hpow1 : M * ((Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ j0) =
              (Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ (j0 + 1) := by
            rw [pow_succ]; ring
          rw [hpow1, hpid]
          set A := Nat.choose (j0 + (pPass + 1)) pPass
          set B := Nat.choose (j0 + (pPass + 1)) (pPass + 1)
          have hsub : (A - 1) + (B - 1) + 1 = A + B - 1 := by omega
          calc 1 + (B - 1) * M ^ (j0 + 1) + (A - 1) * M ^ (j0 + 1)
              ≤ M ^ (j0 + 1) + (B - 1) * M ^ (j0 + 1) + (A - 1) * M ^ (j0 + 1) := by omega
            _ = ((A - 1) + (B - 1) + 1) * M ^ (j0 + 1) := by ring
            _ = (A + B - 1) * M ^ (j0 + 1) := by rw [hsub]
        have hpasR : (1 : ℝ) + (M : ℝ) * (((Nat.choose (j0 + (pPass + 1)) (pPass + 1) - 1) * M ^ j0 : ℕ) : ℝ) +
            (((Nat.choose ((j0 + 1) + pPass) pPass - 1) * M ^ (j0 + 1) : ℕ) : ℝ) ≤
            (((Nat.choose ((j0 + 1) + (pPass + 1)) (pPass + 1) - 1) * M ^ (j0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast hpas
        linarith
      have hqErr' : ∀ t < j0 + 1, |(S : ℝ) * (accR :: qRevR).reverse.getD t 0 - ((accI :: qRevI).reverse.getD t 0 : ℝ)| ≤
          (((Nat.choose (t + (pPass + 1)) (pPass + 1) - 1) * M ^ t : ℕ) : ℝ) := by
        intro t ht
        rw [List.reverse_cons, List.reverse_cons]
        by_cases hlt : t < j0
        · have h1 : (qRevR.reverse ++ [accR]).getD t 0 = qRevR.reverse.getD t 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hqR]; exact hlt)]
          have h2 : (qRevI.reverse ++ [accI]).getD t 0 = qRevI.reverse.getD t 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hqI]; exact hlt)]
          rw [h1, h2]; exact hqErr t hlt
        · have hteq : t = j0 := by omega
          rw [hteq]
          have h1 : (qRevR.reverse ++ [accR]).getD j0 0 = accR := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq (by rw [List.length_reverse, hqR]))]
            rw [List.length_reverse, hqR, Nat.sub_self]; simp
          have h2 : (qRevI.reverse ++ [accI]).getD j0 0 = accI := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq (by rw [List.length_reverse, hqI]))]
            rw [List.length_reverse, hqI, Nat.sub_self]; simp
          rw [h1, h2]; exact haccErr
      have hrest' : ∀ k < cs.length, |(S : ℝ) * cs.getD k 0 - (is.getD k 0 : ℝ)| ≤
          (((Nat.choose (((j0 + 1) + 1 + k) + pPass) pPass - 1) * M ^ ((j0 + 1) + 1 + k) : ℕ) : ℝ) := by
        intro k hk
        simpa [show j0 + 1 + (k + 1) = (j0 + 1) + 1 + k by omega] using hrestErr (k + 1) (Nat.succ_lt_succ hk)
      have hrec := ih is nxtR nxtI (j0 + 1) (accR :: qRevR) (accI :: qRevI) hlen
        (by simp [hqR]) (by simp [hqI]) hqErr' hnxtErr hrest'
      simpa [show j0 + 1 + cs.length = j0 + (cs.length + 1) by omega] using hrec

lemma hornerPure_err {mP : ℤ} {M pPass : ℕ}
    (hM1 : 1 ≤ M) (hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ))
    {pR : List ℝ} {pI : List ℤ} (hlen : pR.length = pI.length)
    (herr : ∀ j < pR.length, |(S : ℝ) * pR.getD j 0 - (pI.getD j 0 : ℝ)| ≤
      (((Nat.choose (j + pPass) pPass - 1) * M ^ j : ℕ) : ℝ)) :
    let resR := realHorner ((mP : ℝ) / S) pR
    let resI := hornerPure mP pI
    resR.2.length = resI.2.length ∧
    resI.2.length = pR.length - 1 ∧
    |(S : ℝ) * resR.1 - (resI.1 : ℝ)| ≤
      (((Nat.choose ((pR.length - 1) + (pPass + 1)) (pPass + 1) - 1) * M ^ (pR.length - 1) : ℕ) : ℝ) ∧
    (∀ j < resI.2.length, |(S : ℝ) * resR.2.getD j 0 - (resI.2.getD j 0 : ℝ)| ≤
      (((Nat.choose (j + (pPass + 1)) (pPass + 1) - 1) * M ^ j : ℕ) : ℝ)) := by
  cases pR with
  | nil =>
    cases pI with
    | cons _ _ => simp at hlen
    | nil => simp [realHorner, hornerPure]
  | cons cr cs =>
    cases pI with
    | nil => simp at hlen
    | cons ci is =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [realHorner, hornerPure, List.length_cons, Nat.add_sub_cancel]
      have h0 : |(S : ℝ) * cr - (ci : ℝ)| ≤ 0 := by
        have h := herr 0 (Nat.succ_pos _)
        simpa [Nat.choose_self] using h
      have hacc : |(S : ℝ) * cr - (ci : ℝ)| ≤
          (((Nat.choose (0 + (pPass + 1)) (pPass + 1) - 1) * M ^ 0 : ℕ) : ℝ) := by
        simpa [Nat.choose_self] using h0
      have hrest : ∀ k < cs.length, |(S : ℝ) * cs.getD k 0 - (is.getD k 0 : ℝ)| ≤
          (((Nat.choose ((0 + 1 + k) + pPass) pPass - 1) * M ^ (0 + 1 + k) : ℕ) : ℝ) := by
        intro k hk
        simpa [show 0 + 1 + k = k + 1 by omega] using herr (k + 1) (Nat.succ_lt_succ hk)
      simpa using hornerPureGo_err hM1 hmBnd cs is cr ci 0 [] [] hlen rfl rfl (by intro _ h; omega) hacc hrest

-- Full Ruffini-Horner shift soundness.
private lemma polyShiftHornerGo_sound {mP hP : ℤ} {M d : ℕ}
    (hM1 : 1 ≤ M) (hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ)) (hhBnd : |(hP : ℝ) / S| ≤ 1) :
    ∀ (fuel k : ℕ) (pR : List ℝ) (pI : List ℤ) (hp : ℤ),
      pR.length = fuel → pR.length = pI.length → fuel + k = d + 1 →
      |((hP : ℝ) / S) ^ k - (hp : ℝ) / S| ≤ (k : ℝ) / S →
      (∀ j < pR.length, |(S : ℝ) * pR.getD j 0 - (pI.getD j 0 : ℝ)| ≤
        (((Nat.choose (j + k) k - 1) * M ^ j : ℕ) : ℝ)) →
      let out := polyShiftHornerGo mP hP M d fuel pI hp k
      out.length = fuel ∧
      ∃ f : ℕ → ℝ,
        (∀ r < fuel, |(S : ℝ) * f r - ((out.getD r (0, 0)).1 : ℝ)| ≤ ((out.getD r (0, 0)).2 : ℝ)) ∧
        (∀ u : ℝ, evalRealHTL pR ((mP : ℝ) / S + (hP : ℝ) / S * u) * (((hP : ℝ) / S) ^ k * u ^ k) =
          ∑ r ∈ Finset.range fuel, f r * u ^ (k + r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k pR pI hp hlen _ _ _ _
    cases pR with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨rfl, fun _ => 0, fun _ h => by omega, fun _ => by simp [evalRealHTL]⟩
  | succ fuel ih =>
    intro k pR pI hp hlen hlenEq hdk hhp herr
    cases pI with
    | nil => exfalso; rw [hlen] at hlenEq; simp at hlenEq
    | cons _ _ =>
      dsimp only [polyShiftHornerGo]
      set m := (mP : ℝ) / S; set h := (hP : ℝ) / S
      obtain ⟨hqLenEq, hqLen, hremErr, hqErr⟩ := hornerPure_err hM1 hmBnd hlenEq herr
      have hqLenR : (realHorner m pR).2.length = fuel := by
        rw [(realHorner_spec m 0 pR).1, hlen]; omega
      have hhpN : |h ^ (k + 1) - (intDivPos (Int.mul hp hP) S : ℝ) / S| ≤ ((k + 1 : ℕ) : ℝ) / S := by
        have hd := intDivPos_abs_err (Int.mul hp hP) S_pos
        have hrew : h ^ (k + 1) - (intDivPos (Int.mul hp hP) S : ℝ) / S =
            h * (h ^ k - (hp : ℝ) / S) +
            ((((Int.mul hp hP : ℤ) : ℝ) / S - (intDivPos (Int.mul hp hP) S : ℝ)) / S) := by
          change ((hP : ℝ) / S) ^ (k + 1) - (intDivPos (Int.mul hp hP) S : ℝ) / S =
            ((hP : ℝ) / S) * (((hP : ℝ) / S) ^ k - (hp : ℝ) / S) +
            ((((hp * hP : ℤ) : ℝ) / S - (intDivPos (Int.mul hp hP) S : ℝ)) / S)
          rw [pow_succ]; push_cast; field_simp [Sr_pos.ne']; ring
        rw [hrew]
        have ht := abs_add_le (h * (h ^ k - (hp : ℝ) / S))
          ((((Int.mul hp hP : ℤ) : ℝ) / S - (intDivPos (Int.mul hp hP) S : ℝ)) / S)
        have h1 : |h * (h ^ k - (hp : ℝ) / S)| ≤ (k : ℝ) / S := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hhBnd).trans hhp
        have h2 : |(((Int.mul hp hP : ℤ) : ℝ) / S - (intDivPos (Int.mul hp hP) S : ℝ)) / S| ≤ 1 / S := by
          rw [abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hd Sr_pos.le
        rw [Nat.cast_add, Nat.cast_one, add_div]; linarith
      obtain ⟨houtLen, fTail, hfTailErr, hfTailEq⟩ :=
        ih (k + 1) (realHorner m pR).2 (hornerPure mP _).2 (intDivPos (Int.mul hp hP) S)
          hqLenR hqLenEq (by omega) hhpN (by
            intro j hj; simpa [hqLenEq] using hqErr j (by omega))
      refine ⟨by cases Nat.beq k 0 <;> (simp only [List.length_cons]; exact congrArg Nat.succ houtLen), fun r => if r = 0 then (realHorner m pR).1 * h ^ k else fTail (r - 1), ?_, ?_⟩
      · intro r hr
        cases r with
        | zero =>
          simp only [↓reduceIte, List.getD_cons_zero]
          set remR := (realHorner m pR).1
          set remI := (hornerPure mP _).1
          set eRem := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) (Nat.add k 1)) 1) (natPowFast M (Nat.sub d k))
          have heRemEq : eRem = (Nat.choose (fuel + (k + 1)) (k + 1) - 1) * M ^ fuel := by
            change (chooseUp (d + 1) (k + 1) - 1) * natPowFast M (d - k) = _
            rw [chooseUp_eq, natPowFast_eq]
            have h1 : d + 1 = fuel + (k + 1) := by omega
            have h2 : d - k = fuel := by omega
            rw [h1, h2]
          have hremErr' : |(S : ℝ) * remR - (remI : ℝ)| ≤ (eRem : ℝ) := by
            rw [heRemEq]; simpa [hlen] using hremErr
          cases hk0 : Nat.beq k 0 with
          | true =>
            have hk : k = 0 := by cases k <;> simp_all
            subst hk; simp [hremErr']
          | false =>
            dsimp only
            have hdiv := intDivPos_abs_err (Int.mul remI hp) S_pos
            have hrew2 : (S : ℝ) * (remR * h ^ k) - (intDivPos (Int.mul remI hp) S : ℝ) =
                h ^ k * ((S : ℝ) * remR - (remI : ℝ)) +
                (remI : ℝ) * (h ^ k - (hp : ℝ) / S) +
                (((Int.mul remI hp : ℤ) : ℝ) / S - (intDivPos (Int.mul remI hp) S : ℝ)) := by
              change (S : ℝ) * (remR * h ^ k) - (intDivPos (Int.mul remI hp) S : ℝ) =
                h ^ k * ((S : ℝ) * remR - (remI : ℝ)) +
                (remI : ℝ) * (h ^ k - (hp : ℝ) / S) +
                (((remI * hp : ℤ) : ℝ) / S - (intDivPos (Int.mul remI hp) S : ℝ))
              push_cast; field_simp [Sr_pos.ne']; ring
            rw [hrew2]
            have ht1 := abs_add_le (h ^ k * ((S : ℝ) * remR - (remI : ℝ)) + (remI : ℝ) * (h ^ k - (hp : ℝ) / S))
              (((Int.mul remI hp : ℤ) : ℝ) / S - (intDivPos (Int.mul remI hp) S : ℝ))
            have ht2 := abs_add_le (h ^ k * ((S : ℝ) * remR - (remI : ℝ))) ((remI : ℝ) * (h ^ k - (hp : ℝ) / S))
            have hA : |h ^ k * ((S : ℝ) * remR - (remI : ℝ))| ≤ (eRem : ℝ) := by
              rw [abs_mul, abs_pow]
              exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg h) hhBnd)).trans hremErr'
            have hB : |(remI : ℝ) * (h ^ k - (hp : ℝ) / S)| ≤ (mulCeilSP (Nat.add remI.natAbs eRem) k : ℝ) := by
              rw [abs_mul]
              have hrI : |(remI : ℝ)| ≤ ((Nat.add remI.natAbs eRem : ℕ) : ℝ) := by
                rw [← int_natAbs_cast_eq remI]
                change (remI.natAbs : ℝ) ≤ ((remI.natAbs + eRem : ℕ) : ℝ)
                push_cast; linarith
              have hm := mul_le_mul hrI hhp (abs_nonneg _) (by positivity)
              have hmulC := mulCeilSP_le (Nat.add remI.natAbs eRem) k
              linarith [show ((Nat.add remI.natAbs eRem : ℕ) : ℝ) * ((k : ℝ) / S) =
                (((Nat.add remI.natAbs eRem : ℕ) : ℝ) * (k : ℝ)) / S by ring]
            change _ ≤ ((1 + (eRem + mulCeilSP (Nat.add remI.natAbs eRem) k) : ℕ) : ℝ)
            push_cast; linarith
        | succ r =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_cons_succ]
          exact hfTailErr r (Nat.lt_of_succ_lt_succ hr)
      · intro u
        have hsp := (realHorner_spec m (m + h * u) pR).2
        have hxm : m + h * u - m = h * u := by ring
        rw [hsp, hxm, add_mul, Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, add_zero]
        have hstep : h * u * evalRealHTL (realHorner m pR).2 (m + h * u) * (h ^ k * u ^ k) =
            evalRealHTL (realHorner m pR).2 (m + h * u) * (h ^ (k + 1) * u ^ (k + 1)) := by
          rw [pow_succ, pow_succ]; ring
        rw [hstep, hfTailEq u]
        have hsum : ∑ x ∈ Finset.range fuel, fTail x * u ^ (k + 1 + x) =
            ∑ x ∈ Finset.range fuel, fTail x * u ^ (k + (x + 1)) := by
          refine Finset.sum_congr rfl fun x _ => by rw [show k + 1 + x = k + (x + 1) by omega]
        rw [hsum]; ring

theorem polyShiftHorner1Int_sound {coeff : List ℤ} {mP hP : ℤ}
    (hhBnd : |(hP : ℝ) / S| ≤ 1) :
    let out := polyShiftHorner1Int coeff mP hP
    ∃ f : ℕ → ℝ,
      (∀ r < out.length, |(S : ℝ) * f r - ((out.getD r (0, 0)).1 : ℝ)| ≤ ((out.getD r (0, 0)).2 : ℝ)) ∧
      (∀ u : ℝ, evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) =
        ∑ r ∈ Finset.range out.length, f r * u ^ r) := by
  cases coeff with
  | nil =>
    refine ⟨fun _ => 0, ?_, fun _ => by simp [polyShiftHorner1Int, evalHighToLow]⟩
    intro r hr
    have hr0 : r = 0 := by simp [polyShiftHorner1Int] at hr; omega
    subst hr0; simp [polyShiftHorner1Int]
  | cons c0 rest =>
    dsimp only [polyShiftHorner1Int]
    set cs := c0 :: rest
    set M := max1Nat (Nat.div (Nat.add Sm1 mP.natAbs) S)
    have hM1 : 1 ≤ M := (max1Nat_spec _).1
    have hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ) := by
      have h1 : |(mP : ℝ)| = (mP.natAbs : ℝ) := (int_natAbs_cast_eq mP).symm
      rw [abs_div, abs_of_pos Sr_pos, h1]
      have hceil : (mP.natAbs : ℝ) / S ≤ ((Nat.div (Nat.add Sm1 mP.natAbs) S : ℕ) : ℝ) := by
        have hSm1 : Sm1 + 1 = S := by decide
        have hdm := Nat.div_add_mod (Sm1 + mP.natAbs) S
        have hlt := Nat.mod_lt (Sm1 + mP.natAbs) S_pos
        have hn : mP.natAbs ≤ ((Sm1 + mP.natAbs) / S) * S := by rw [Nat.mul_comm] at hdm; omega
        rw [div_le_iff₀ Sr_pos]; exact_mod_cast hn
      have h2 : ((Nat.div (Nat.add Sm1 mP.natAbs) S : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (max1Nat_spec _).2
      linarith
    have hSI : (SI : ℝ) = (S : ℝ) := SI_cast
    have herr0 : ∀ j < (cs.map (fun c : ℤ => (c : ℝ))).length,
        |(S : ℝ) * (cs.map (fun c : ℤ => (c : ℝ))).getD j 0 -
          ((cs.map (fun c => Int.mul c SI)).getD j 0 : ℝ)| ≤
        (((Nat.choose (j + 0) 0 - 1) * M ^ j : ℕ) : ℝ) := by
      intro j hj
      rw [List.length_map] at hj
      have h1 : (cs.map (fun c : ℤ => (c : ℝ))).getD j 0 = (cs.getD j 0 : ℝ) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      have h2 : (cs.map (fun c => Int.mul c SI)).getD j 0 = Int.mul (cs.getD j 0) SI := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      rw [h1, h2]; change |(S : ℝ) * (cs.getD j 0 : ℝ) - ((cs.getD j 0 * SI : ℤ) : ℝ)| ≤ _
      push_cast; rw [hSI, mul_comm (cs.getD j 0 : ℝ) (S : ℝ), sub_self, abs_zero]
      positivity
    have hhp0 : |((hP : ℝ) / S) ^ 0 - (SI : ℝ) / S| ≤ ((0 : ℕ) : ℝ) / S := by
      rw [pow_zero, hSI, div_self Sr_pos.ne', sub_self, abs_zero]; simp
    obtain ⟨houtLen, f, hfErr, hfEq⟩ := polyShiftHornerGo_sound (d := Nat.sub cs.length 1) hM1 hmBnd hhBnd
      cs.length 0 (cs.map (fun c : ℤ => (c : ℝ))) (cs.map (fun c => Int.mul c SI)) SI
      (by simp) (by simp) (by simp [cs]) hhp0 herr0
    refine ⟨f, fun r hr => hfErr r (by omega), fun u => ?_⟩
    rw [houtLen, ← evalRealHTL_map_cast cs]
    simpa using hfEq u

theorem hornerAbsBound_sound {xHi eIn : ℕ} {x : ℝ} (hx : |x| ≤ (xHi : ℝ) / S) :
    ∀ (pR : List ℝ) (pI : List ℤ) (accR : ℝ) (accI : ℕ),
      pR.length = pI.length →
      (S : ℝ) * |accR| ≤ (accI : ℝ) →
      (∀ j < pR.length, |(S : ℝ) * pR.getD j 0 - (pI.getD j 0 : ℝ)| ≤ (eIn : ℝ)) →
      (S : ℝ) * |pR.foldl (fun a c => a * x + c) accR| ≤ (hornerAbsBound xHi eIn pI accI : ℝ) := by
  intro pR; induction pR with
  | nil =>
    intro pI accR accI hlen hacc _
    cases pI with
    | cons _ _ => simp at hlen
    | nil => simpa [hornerAbsBound] using hacc
  | cons cr cs ih =>
    intro pI accR accI hlen hacc herr
    cases pI with
    | nil => simp at hlen
    | cons ci is =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldl_cons, hornerAbsBound]
      have hcr : (S : ℝ) * |cr| ≤ (ci.natAbs : ℝ) + (eIn : ℝ) := by
        have h0 := herr 0 (Nat.succ_pos _)
        simp only [List.getD_cons_zero] at h0
        have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * cr) (ci : ℝ)
        have h2 : |(ci : ℝ)| = (ci.natAbs : ℝ) := (int_natAbs_cast_eq ci).symm
        rw [abs_mul, abs_of_pos Sr_pos] at h1; linarith
      have hacc' : (S : ℝ) * |accR * x + cr| ≤ ((Nat.add (mulCeilSP accI xHi) (Nat.add ci.natAbs eIn) : ℕ) : ℝ) := by
        have ht := abs_add_le (accR * x) cr
        have hax : (S : ℝ) * |accR * x| ≤ (mulCeilSP accI xHi : ℝ) := by
          rw [abs_mul, ← mul_assoc]
          have hm := mul_le_mul hacc hx (abs_nonneg _) (by positivity)
          have hc := mulCeilSP_le accI xHi
          linarith [show (accI : ℝ) * ((xHi : ℝ) / S) = ((accI : ℝ) * (xHi : ℝ)) / S by ring]
        change (S : ℝ) * |accR * x + cr| ≤ ((mulCeilSP accI xHi + (ci.natAbs + eIn) : ℕ) : ℝ)
        push_cast; nlinarith [Sr_pos]
      exact ih is (accR * x + cr) _ hlen hacc' (fun j hj => by simpa using herr (j + 1) (Nat.succ_lt_succ hj))

theorem normPolyItem_sound {negB0 : Bool} {b0Abs b0Lo e0 : ℕ} {f0 fr : ℝ} {ve : ℤ × ℕ}
    (hb0Lo : 0 < b0Lo) (hb0Abs : 0 < b0Abs)
    (hsgn : (if negB0 then (-1 : ℝ) else 1) * f0 = |f0|)
    (hf0Lo : (b0Lo : ℝ) ≤ (S : ℝ) * |f0|)
    (hf0Err : |(S : ℝ) * |f0| - (b0Abs : ℝ)| ≤ (e0 : ℝ))
    (hfrErr : |(S : ℝ) * fr - (ve.1 : ℝ)| ≤ (ve.2 : ℝ)) :
    let res := normPolyItem negB0 b0Abs b0Lo e0 ve
    |(S : ℝ) * (fr / f0) - (res.1 : ℝ)| ≤ (res.2 : ℝ) := by
  intro res
  dsimp only [res, normPolyItem]
  set sgn : ℝ := if negB0 then -1 else 1
  have hsgn_abs : |sgn| = 1 := by cases negB0 <;> simp [sgn]
  have hb0LoR : (0 : ℝ) < (b0Lo : ℝ) := by exact_mod_cast hb0Lo
  have hb0AbsR : (0 : ℝ) < (b0Abs : ℝ) := by exact_mod_cast hb0Abs
  have hf0Pos : 0 < (S : ℝ) * |f0| := lt_of_lt_of_le hb0LoR hf0Lo
  have hf0Ne : f0 ≠ 0 := by
    intro h; rw [h, abs_zero, mul_zero] at hf0Pos; exact lt_irrefl _ hf0Pos
  set sv : ℤ := match negB0 with | true => Int.neg ve.1 | false => ve.1
  have hsv_cast : (sv : ℝ) = sgn * (ve.1 : ℝ) := by
    cases negB0
    · simp [sv, sgn]
    · change ((-ve.1 : ℤ) : ℝ) = sgn * (ve.1 : ℝ); simp [sgn]
  set a : ℤ := intDivPos (Int.mul sv SI) b0Abs
  have hdivErr := intDivPos_abs_err (Int.mul sv SI) hb0Abs
  have ha_real : ((Int.mul sv SI : ℤ) : ℝ) / (b0Abs : ℝ) = (S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ) := by
    change ((sv * SI : ℤ) : ℝ) / (b0Abs : ℝ) = _
    push_cast; rw [hsv_cast, SI_cast]; ring
  rw [ha_real] at hdivErr
  have ha_abs : |(S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)| ≤ (a.natAbs : ℝ) + 1 := by
    have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) (a : ℝ)
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := (int_natAbs_cast_eq a).symm
    linarith
  have hfr_f0 : fr / f0 = (sgn * fr) / |f0| := by
    rw [← hsgn]; field_simp [hf0Ne, show sgn ≠ 0 by cases negB0 <;> simp [sgn]]
  have hdiff : (S : ℝ) * (fr / f0) - (S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ) =
      ((S : ℝ) * (sgn * ((S : ℝ) * fr - (ve.1 : ℝ))) +
        ((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) * ((b0Abs : ℝ) - (S : ℝ) * |f0|)) / ((S : ℝ) * |f0|) := by
    rw [hfr_f0]; field_simp [Sr_pos.ne', (abs_pos.mpr hf0Ne).ne', hb0AbsR.ne']; ring
  have hcore : |(S : ℝ) * (fr / f0) - (S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)| ≤
      (((Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0) : ℕ) : ℝ)) / (b0Lo : ℝ) := by
    rw [hdiff, abs_div, abs_of_pos hf0Pos]
    have ht := abs_add_le ((S : ℝ) * (sgn * ((S : ℝ) * fr - (ve.1 : ℝ))))
      (((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) * ((b0Abs : ℝ) - (S : ℝ) * |f0|))
    have h1 : |(S : ℝ) * (sgn * ((S : ℝ) * fr - (ve.1 : ℝ)))| ≤ (S : ℝ) * (ve.2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos Sr_pos, hsgn_abs, one_mul]
      exact mul_le_mul_of_nonneg_left hfrErr Sr_pos.le
    have h2 : |((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) * ((b0Abs : ℝ) - (S : ℝ) * |f0|)| ≤
        ((a.natAbs : ℝ) + 1) * (e0 : ℝ) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul ha_abs hf0Err (abs_nonneg _) (by positivity)
    have hnum : |(S : ℝ) * (sgn * ((S : ℝ) * fr - (ve.1 : ℝ))) +
        ((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) * ((b0Abs : ℝ) - (S : ℝ) * |f0|)| ≤
        ((Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0) : ℕ) : ℝ) := by
      change _ ≤ ((S * ve.2 + (a.natAbs + 1) * e0 : ℕ) : ℝ)
      push_cast; linarith
    exact div_le_div₀ (Nat.cast_nonneg _) hnum hb0LoR hf0Lo
  have hceil := divCeilNat_le (num := Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0)) hb0Lo
  have htri := abs_sub_le ((S : ℝ) * (fr / f0)) ((S : ℝ) * (sgn * (ve.1 : ℝ)) / (b0Abs : ℝ)) (a : ℝ)
  have hcastR : ((Nat.add 1 (divCeilNat (Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0)) b0Lo) : ℕ) : ℝ) =
      1 + (divCeilNat (Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0)) b0Lo : ℝ) := by
    change ((1 + divCeilNat _ b0Lo : ℕ) : ℝ) = _; push_cast; rfl
  change |(S : ℝ) * (fr / f0) - (a : ℝ)| ≤ ((Nat.add 1 (divCeilNat (Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0)) b0Lo) : ℕ) : ℝ)
  rw [hcastR]; linarith

theorem sumRemDivList_sound {b0Lo : ℕ} (hb0Lo : 0 < b0Lo) {f0 : ℝ}
    (hf0Lo : (b0Lo : ℝ) ≤ (S : ℝ) * |f0|) :
    ∀ (l : List (ℤ × ℕ)) (f : ℕ → ℝ),
      (∀ r < l.length, |(S : ℝ) * f r - ((l.getD r (0, 0)).1 : ℝ)| ≤ ((l.getD r (0, 0)).2 : ℝ)) →
      (S : ℝ) * (∑ r ∈ Finset.range l.length, |f r / f0|) ≤ (sumRemDivList b0Lo l : ℝ) := by
  intro l; induction l with
  | nil => intro _ _; simp [sumRemDivList]
  | cons ve rest ih =>
    intro f hf
    simp only [List.length_cons, Finset.sum_range_succ', sumRemDivList, mul_add]
    have h0 := hf 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero] at h0
    have hSfr : (S : ℝ) * |f 0| ≤ (ve.1.natAbs : ℝ) + (ve.2 : ℝ) := by
      have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * f 0) (ve.1 : ℝ)
      have h2 : |(ve.1 : ℝ)| = (ve.1.natAbs : ℝ) := (int_natAbs_cast_eq ve.1).symm
      rw [abs_mul, abs_of_pos Sr_pos] at h1; linarith
    have hb0LoR : (0 : ℝ) < (b0Lo : ℝ) := by exact_mod_cast hb0Lo
    have hterm : (S : ℝ) * |f 0 / f0| ≤ (divCeilNat (Nat.mul S (Nat.add ve.1.natAbs ve.2)) b0Lo : ℝ) := by
      rw [abs_div]
      have hrew : (S : ℝ) * (|f 0| / |f0|) = ((S : ℝ) * ((S : ℝ) * |f 0|)) / ((S : ℝ) * |f0|) := by
        field_simp [Sr_pos.ne']
      rw [hrew]
      have h1 : ((S : ℝ) * ((S : ℝ) * |f 0|)) / ((S : ℝ) * |f0|) ≤
          ((Nat.mul S (Nat.add ve.1.natAbs ve.2) : ℕ) : ℝ) / (b0Lo : ℝ) := by
        apply div_le_div₀ (by positivity) _ hb0LoR hf0Lo
        change _ ≤ ((S * (ve.1.natAbs + ve.2) : ℕ) : ℝ)
        push_cast; exact mul_le_mul_of_nonneg_left hSfr Sr_pos.le
      exact h1.trans (divCeilNat_le hb0Lo)
    have htail := ih (fun r => f (r + 1)) (fun r hr => by simpa using hf (r + 1) (Nat.succ_lt_succ hr))
    change _ ≤ ((divCeilNat (Nat.mul S (Nat.add ve.1.natAbs ve.2)) b0Lo + sumRemDivList b0Lo rest : ℕ) : ℝ)
    push_cast; linarith

private lemma normPolyN_nil (negB0 : Bool) (b0Abs b0Lo e0 : ℕ) :
    ∀ n : ℕ, normPolyN negB0 b0Abs b0Lo e0 n [] = (List.replicate n 0, 0, 0)
  | 0 => rfl
  | n + 1 => by simp [normPolyN, normPolyN_nil negB0 b0Abs b0Lo e0 n, List.replicate_succ]

theorem normPolyN_sound {negB0 : Bool} {b0Abs b0Lo e0 : ℕ} {f0 : ℝ}
    (hb0Lo : 0 < b0Lo) (hb0Abs : 0 < b0Abs)
    (hsgn : (if negB0 then (-1 : ℝ) else 1) * f0 = |f0|)
    (hf0Lo : (b0Lo : ℝ) ≤ (S : ℝ) * |f0|)
    (hf0Err : |(S : ℝ) * |f0| - (b0Abs : ℝ)| ≤ (e0 : ℝ)) :
    ∀ (n : ℕ) (l : List (ℤ × ℕ)) (f : ℕ → ℝ),
      (∀ r < l.length, |(S : ℝ) * f r - ((l.getD r (0, 0)).1 : ℝ)| ≤ ((l.getD r (0, 0)).2 : ℝ)) →
      let res := normPolyN negB0 b0Abs b0Lo e0 n l
      res.1.length = n ∧
      (∑ k ∈ Finset.range n, |(res.1.getD k 0 : ℝ)|) = (res.2.1 : ℝ) ∧
      ∀ u : ℝ, |u| ≤ 1 →
        |(S : ℝ) * (∑ r ∈ Finset.range l.length, (f r / f0) * u ^ (r + 1)) -
          ∑ k ∈ Finset.range n, (res.1.getD k 0 : ℝ) * u ^ (k + 1)| ≤ (res.2.2 : ℝ) := by
  intro n; induction n with
  | zero =>
    intro l f hf
    refine ⟨rfl, by simp [normPolyN], fun u hu => ?_⟩
    simp only [normPolyN, Finset.range_zero, Finset.sum_empty, sub_zero]
    have h1 : |(S : ℝ) * ∑ r ∈ Finset.range l.length, (f r / f0) * u ^ (r + 1)| ≤
        (S : ℝ) * ∑ r ∈ Finset.range l.length, |f r / f0| := by
      rw [abs_mul, abs_of_pos Sr_pos]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)) Sr_pos.le
      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
    exact h1.trans (sumRemDivList_sound hb0Lo hf0Lo l f hf)
  | succ n ih =>
    intro l f hf
    cases l with
    | nil =>
      rw [normPolyN_nil]
      refine ⟨by simp, ?_, fun u _ => ?_⟩
      · have hz : ∀ k ∈ Finset.range (n + 1), |((List.replicate (n + 1) (0 : ℤ)).getD k 0 : ℝ)| = 0 := fun k hk => by
          rw [Finset.mem_range] at hk
          simp [List.getD_eq_getElem?_getD, hk]
        rw [Finset.sum_eq_zero hz]; simp
      · have hz : ∀ k ∈ Finset.range (n + 1), ((List.replicate (n + 1) (0 : ℤ)).getD k 0 : ℝ) * u ^ (k + 1) = 0 := fun k hk => by
          rw [Finset.mem_range] at hk
          simp [List.getD_eq_getElem?_getD, hk]
        rw [Finset.sum_eq_zero hz]; simp
    | cons ve rest =>
      dsimp only [normPolyN]
      obtain ⟨hlen, hsumA, hrem⟩ := ih rest (fun r => f (r + 1)) (fun r hr => by simpa using hf (r + 1) (Nat.succ_lt_succ hr))
      set it := normPolyItem negB0 b0Abs b0Lo e0 ve
      have hit := normPolyItem_sound hb0Lo hb0Abs hsgn hf0Lo hf0Err (by simpa using hf 0 (Nat.succ_pos _))
      refine ⟨by simp [hlen], ?_, ?_⟩
      · rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, hsumA]
        have habs : |(it.1 : ℝ)| = (it.1.natAbs : ℝ) := (int_natAbs_cast_eq it.1).symm
        change _ = ((it.1.natAbs + (normPolyN negB0 b0Abs b0Lo e0 n rest).2.1 : ℕ) : ℝ)
        push_cast; rw [habs]; ring
      · intro u hu
        simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, mul_add]
        have h1 : |(S : ℝ) * ((f 0 / f0) * u ^ 1) - (it.1 : ℝ) * u ^ 1| ≤ (it.2 : ℝ) := by
          rw [show (S : ℝ) * ((f 0 / f0) * u ^ 1) - (it.1 : ℝ) * u ^ 1 =
              ((S : ℝ) * (f 0 / f0) - (it.1 : ℝ)) * u by ring, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hit
        have h2 : |(S : ℝ) * (∑ x ∈ Finset.range rest.length, (f (x + 1) / f0) * u ^ (x + 1 + 1)) -
            ∑ k ∈ Finset.range n, ((normPolyN negB0 b0Abs b0Lo e0 n rest).1.getD k 0 : ℝ) * u ^ (k + 1 + 1)| ≤
            ((normPolyN negB0 b0Abs b0Lo e0 n rest).2.2 : ℝ) := by
          have hfac : (S : ℝ) * (∑ x ∈ Finset.range rest.length, (f (x + 1) / f0) * u ^ (x + 1 + 1)) -
              ∑ k ∈ Finset.range n, ((normPolyN negB0 b0Abs b0Lo e0 n rest).1.getD k 0 : ℝ) * u ^ (k + 1 + 1) =
              u * ((S : ℝ) * (∑ x ∈ Finset.range rest.length, (f (x + 1) / f0) * u ^ (x + 1)) -
                ∑ k ∈ Finset.range n, ((normPolyN negB0 b0Abs b0Lo e0 n rest).1.getD k 0 : ℝ) * u ^ (k + 1)) := by
            rw [mul_sub, ← mul_assoc, mul_comm u (S : ℝ), mul_assoc]
            congr 1
            · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
          rw [hfac, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hrem u hu)
        have hrew : (S : ℝ) * (∑ x ∈ Finset.range rest.length, (f (x + 1) / f0) * u ^ (x + 1 + 1)) +
            (S : ℝ) * ((f 0 / f0) * u ^ 1) -
            (∑ k ∈ Finset.range n, ((normPolyN negB0 b0Abs b0Lo e0 n rest).1.getD k 0 : ℝ) * u ^ (k + 1 + 1) +
              (it.1 : ℝ) * u ^ 1) =
            ((S : ℝ) * ((f 0 / f0) * u ^ 1) - (it.1 : ℝ) * u ^ 1) +
            ((S : ℝ) * (∑ x ∈ Finset.range rest.length, (f (x + 1) / f0) * u ^ (x + 1 + 1)) -
              ∑ k ∈ Finset.range n, ((normPolyN negB0 b0Abs b0Lo e0 n rest).1.getD k 0 : ℝ) * u ^ (k + 1 + 1)) := by ring
        rw [hrew]
        change _ ≤ ((it.2 + (normPolyN negB0 b0Abs b0Lo e0 n rest).2.2 : ℕ) : ℝ)
        push_cast
        exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma abs_log_sub_log_le_div {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  wlog hle : x ≤ y generalizing x y
  · have h := this hy hx hy0 hx0 (le_of_not_ge hle)
    rw [abs_sub_comm, abs_sub_comm x y]; exact h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn Real.log (Set.Icc x y) :=
    fun z hz => (Real.continuousAt_log (lt_of_lt_of_le hx0 hz.1).ne').continuousWithinAt
  have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt Real.log z⁻¹ z :=
    fun z hz => Real.hasDerivAt_log (lt_trans hx0 hz.1).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun z => z⁻¹) hlt hcont hderiv
  have hξc : c ≤ ξ := le_trans hx (le_of_lt hξ.1)
  have hξ0 : 0 < ξ := lt_of_lt_of_le hc hξc
  have heq : Real.log y - Real.log x = ξ⁻¹ * (y - x) := by
    have hyx : y - x ≠ 0 := by linarith
    field_simp [hyx] at hslope ⊢; linarith
  rw [abs_sub_comm, heq, abs_mul, abs_of_pos (inv_pos.mpr hξ0), abs_sub_comm x y, abs_of_pos (by linarith)]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by linarith) hc hξc

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    have hfs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [h1, Finset.sum_insert hi,
      intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
        ((cont_finset_sum s f hfs).intervalIntegrable a b),
      ih hfs]

theorem ode_ftc_sound {D : ℕ} {a L : ℕ → ℝ} {ρA E : ℝ}
    (_hρ0 : 0 ≤ ρA) (hρ1 : ρA < 1)
    (hAsum : ∑ k ∈ Finset.Icc 1 D, |a k| ≤ ρA)
    (hE : ∑ r ∈ Finset.range (2 * D + 1),
      |(∑ j ∈ Finset.range (r + 1),
          (if j < D then ((j + 1 : ℕ) : ℝ) * L (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ D then a (r - j) else 0)) -
        (if r < D then ((r + 1 : ℕ) : ℝ) * a (r + 1) else 0)| / ((r + 1 : ℕ) : ℝ) ≤ E) :
    ∀ u : ℝ, |u| ≤ 1 →
      |(∑ k ∈ Finset.Icc 1 D, L k * u ^ k) -
        Real.log (1 + ∑ k ∈ Finset.Icc 1 D, a k * u ^ k)| ≤ E / (1 - ρA) := by
  intro u hu
  let fA : ℝ → ℝ := fun t => 1 + ∑ k ∈ Finset.Icc 1 D, a k * t ^ k
  let fL : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 D, L k * t ^ k
  let fA' : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 D, ((k : ℕ) : ℝ) * a k * t ^ (k - 1)
  let fL' : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 D, ((k : ℕ) : ℝ) * L k * t ^ (k - 1)
  have hfA_ge : ∀ t : ℝ, |t| ≤ 1 → 1 - ρA ≤ fA t := by
    intro t ht
    have h1 : |∑ k ∈ Finset.Icc 1 D, a k * t ^ k| ≤ ρA := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans hAsum)
      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
    have := (abs_le.mp h1).1; dsimp only [fA]; linarith
  have hfA_pos : ∀ t : ℝ, |t| ≤ 1 → 0 < fA t := fun t ht => lt_of_lt_of_le (by linarith) (hfA_ge t ht)
  have hderivA : ∀ t : ℝ, HasDerivAt fA (fA' t) t := by
    intro t
    have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hsum : HasDerivAt (fun s => ∑ k ∈ Finset.Icc 1 D, a k * s ^ k) (fA' t) t :=
      HasDerivAt.fun_sum (u := Finset.Icc 1 D) (A := fun k s => a k * s ^ k)
        (A' := fun k => ((k : ℕ) : ℝ) * a k * t ^ (k - 1)) fun k _ => by
          have hp := (hasDerivAt_pow k t).const_mul (a k)
          convert hp using 1; ring
    convert h0.add hsum using 1; ring
  have hderivL : ∀ t : ℝ, HasDerivAt fL (fL' t) t := by
    intro t
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 D) (A := fun k s => L k * s ^ k)
      (A' := fun k => ((k : ℕ) : ℝ) * L k * t ^ (k - 1)) fun k _ => by
        have hp := (hasDerivAt_pow k t).const_mul (L k)
        convert hp using 1; ring
  let cLp : ℕ → ℝ := fun j => if j < D then ((j + 1 : ℕ) : ℝ) * L (j + 1) else 0
  let cA : ℕ → ℝ := fun m => if m = 0 then (1 : ℝ) else if m ≤ D then a m else 0
  let cAp : ℕ → ℝ := fun r => if r < D then ((r + 1 : ℕ) : ℝ) * a (r + 1) else 0
  let eCoeff : ℕ → ℝ := fun r => (∑ j ∈ Finset.range (r + 1), cLp j * cA (r - j)) - cAp r
  have hpoly_id : ∀ t : ℝ, fL' t * fA t - fA' t = ∑ r ∈ Finset.range (2 * D + 1), eCoeff r * t ^ r := by
    intro t
    have hLp : fL' t = ∑ j ∈ Finset.range (D + 1), cLp j * t ^ j := by
      dsimp only [fL', cLp]
      rw [Finset.sum_range_succ]; simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hlt : k - 1 < D := by omega
        have hk1 : k - 1 + 1 = k := by omega
        simp [hlt, hk1]
    have hAe : fA t = ∑ m ∈ Finset.range (D + 1), cA m * t ^ m := by
      dsimp only [fA, cA]
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hk0 : k ≠ 0 := by omega
        have hk1 : k - 1 + 1 = k := by omega
        have hkD : k ≤ D := hk.2
        simp [hk1, hk0, hkD]
    have hAp : fA' t = ∑ r ∈ Finset.range (2 * D + 1), cAp r * t ^ r := by
      dsimp only [fA', cAp]
      have hsub : ∑ r ∈ Finset.range D, ((r + 1 : ℕ) : ℝ) * a (r + 1) * t ^ r =
          ∑ r ∈ Finset.range (2 * D + 1), (if r < D then ((r + 1 : ℕ) : ℝ) * a (r + 1) else 0) * t ^ r := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by omega : D ≤ 2 * D + 1))]
        · refine Finset.sum_congr rfl fun r hr => by simp only [Finset.mem_range.mp hr, ↓reduceIte]
        · intro r _ hrD; rw [Finset.mem_range] at hrD; simp [hrD]
      rw [← hsub]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk; simp [show k - 1 + 1 = k by omega]
    have hprod : (∑ j ∈ Finset.range (D + 1), cLp j * t ^ j) * (∑ m ∈ Finset.range (D + 1), cA m * t ^ m) =
        ∑ r ∈ Finset.range (2 * D + 1), (∑ j ∈ Finset.range (r + 1), cLp j * cA (r - j)) * t ^ r := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hre : ∀ r ∈ Finset.range (2 * D + 1),
          (∑ j ∈ Finset.range (r + 1), cLp j * cA (r - j)) * t ^ r =
          ∑ j ∈ Finset.range (D + 1), ∑ m ∈ Finset.range (D + 1),
            if j + m = r then cLp j * t ^ j * (cA m * t ^ m) else 0 := by
        intro r _
        rw [Finset.sum_mul]
        have hinner : ∀ j ∈ Finset.range (D + 1),
            ∑ m ∈ Finset.range (D + 1), (if j + m = r then cLp j * t ^ j * (cA m * t ^ m) else 0) =
            if j ≤ r ∧ r - j < D + 1 then cLp j * cA (r - j) * t ^ r else 0 := by
          intro j _
          by_cases hcond : j ≤ r ∧ r - j < D + 1
          · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
            rw [Finset.sum_eq_single (r - j)]
            · rw [ite_eq_left_iff.mpr fun h => absurd (by omega : j + (r - j) = r) h]
              rw [show t ^ r = t ^ j * t ^ (r - j) by rw [← pow_add, show j + (r - j) = r by omega]]; ring
            · intro m _ hne; rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
            · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
          · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
            rw [Finset.sum_eq_zero]
            intro m hm; rw [Finset.mem_range] at hm; rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
        rw [Finset.sum_congr rfl hinner]
        have hfilt : ∑ j ∈ Finset.range (D + 1), (if j ≤ r ∧ r - j < D + 1 then cLp j * cA (r - j) * t ^ r else 0) =
            ∑ j ∈ Finset.range (r + 1), cLp j * cA (r - j) * t ^ r := by
          have hsub1 : ∀ j ∈ Finset.range (D + 1),
              (if j ≤ r ∧ r - j < D + 1 then cLp j * cA (r - j) * t ^ r else 0) =
              if j ≤ r then cLp j * cA (r - j) * t ^ r else 0 := by
            intro j _; by_cases hjr : j ≤ r
            · by_cases hrm : r - j < D + 1
              · simp [hjr, hrm]
              · simp only [hjr, hrm, and_false, ↓reduceIte]
                have hzero : cA (r - j) = 0 := by dsimp only [cA]; simp [show r - j ≠ 0 by omega, show ¬r - j ≤ D by omega]
                simp [hzero]
            · simp [hjr]
          rw [Finset.sum_congr rfl hsub1]
          symm
          have hsub2 : ∑ j ∈ Finset.range (r + 1), cLp j * cA (r - j) * t ^ r =
              ∑ j ∈ Finset.range (min (D + 1) (r + 1)), cLp j * cA (r - j) * t ^ r := by
            symm
            exact Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun j hj hmin => by
              rw [Finset.mem_range] at hj hmin
              have hjD : ¬j < D := by omega
              dsimp only [cLp]; simp [hjD]
          rw [hsub2]
          rw [← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        exact hfilt.symm
      symm
      rw [Finset.sum_congr rfl hre]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hj hm
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, show j + m < 2 * D + 1 by omega]
    rw [hLp, hAe, hAp, hprod, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [eCoeff]; ring
  -- Apply the fundamental theorem of calculus on [0, u].
  let H : ℝ → ℝ := fun s => fL s - Real.log (fA s)
  let G : ℝ → ℝ := fun s => (fL' s * fA s - fA' s) / fA s
  have hH0 : H 0 = 0 := by
    dsimp only [H, fL, fA]
    have hz1 : ∑ k ∈ Finset.Icc 1 D, L k * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    have hz2 : ∑ k ∈ Finset.Icc 1 D, a k * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    rw [hz1, hz2, add_zero, Real.log_one, sub_self]
  have hmem_uIcc : ∀ t ∈ Set.uIcc (0 : ℝ) u, |t| ≤ 1 := by
    intro t ht; rw [Set.mem_uIcc] at ht; rw [abs_le] at hu ⊢; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hderivH : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt H (G t) t := by
    intro t ht
    have hpos := hfA_pos t (hmem_uIcc t ht)
    have hsub := (hderivL t).sub ((hderivA t).log hpos.ne')
    convert hsub using 1; dsimp only [G]; field_simp [hpos.ne']
  have hcontG : ContinuousOn G (Set.uIcc (0 : ℝ) u) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (hfA_pos t (hmem_uIcc t ht)).ne'
    · exact ((cont_finset_sum _ _ fun k _ => continuous_const.mul (continuous_pow _)).mul
        (continuous_const.add (cont_finset_sum _ _ fun k _ => continuous_const.mul (continuous_pow _)))).sub
        (cont_finset_sum _ _ fun k _ => continuous_const.mul (continuous_pow _)) |>.continuousOn
    · exact (continuous_const.add (cont_finset_sum _ _ fun k _ => continuous_const.mul (continuous_pow _))).continuousOn
  have hftc : ∫ t in (0 : ℝ)..u, G t = H u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivH (hcontG.intervalIntegrable)
    rw [hH0, sub_zero] at h; exact h
  rw [← show H u = (∑ k ∈ Finset.Icc 1 D, L k * u ^ k) - Real.log (1 + ∑ k ∈ Finset.Icc 1 D, a k * u ^ k) from rfl]
  rw [← hftc]
  let B : ℝ → ℝ := fun t => (∑ r ∈ Finset.range (2 * D + 1), |eCoeff r| * |t| ^ r) / (1 - ρA)
  have h1mPos : 0 < 1 - ρA := by linarith
  have hGbnd : ∀ t ∈ Set.uIcc (0 : ℝ) u, |G t| ≤ B t := by
    intro t ht
    have ht1 := hmem_uIcc t ht
    dsimp only [G, B]
    rw [abs_div, abs_of_pos (hfA_pos t ht1), hpoly_id t]
    refine div_le_div₀ (by positivity) ?_ h1mPos (hfA_ge t ht1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_pow]
  have hBint : IntervalIntegrable B volume 0 u := by
    refine (Continuous.intervalIntegrable ?_ 0 u)
    exact (cont_finset_sum _ _ fun r _ => (continuous_const.mul (continuous_abs.pow r))).div_const _
  -- Bound |∫_0^u G t| <= ∫_0^|u| B s ds <= E / (1 - ρA).
  have hB_eval : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∫ t in (0 : ℝ)..s, B t ≤ E / (1 - ρA) := by
    intro s hs0 hs1
    have hBeq : ∀ t ∈ Set.Icc (0 : ℝ) s, B t =
        (∑ r ∈ Finset.range (2 * D + 1), |eCoeff r| * t ^ r) / (1 - ρA) := by
      intro t ht; dsimp only [B]; congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [abs_of_nonneg ht.1]
    have hint1 : ∫ t in (0 : ℝ)..s, B t =
        (∑ r ∈ Finset.range (2 * D + 1), |eCoeff r| * (s ^ (r + 1) / ((r + 1 : ℕ) : ℝ))) / (1 - ρA) := by
      rw [intervalIntegral.integral_congr (fun t ht => hBeq t (by rwa [Set.uIcc_of_le hs0] at ht))]
      rw [intervalIntegral.integral_div, int_finset_sum (Finset.range (2 * D + 1)) (fun r x => |eCoeff r| * x ^ r) 0 s fun r _ => continuous_const.mul (continuous_pow r)]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
      push_cast; rfl
    rw [hint1]
    refine div_le_div_of_nonneg_right ?_ h1mPos.le
    refine (Finset.sum_le_sum fun r _ => ?_).trans hE
    have hsp : s ^ (r + 1) ≤ 1 := pow_le_one₀ hs0 hs1
    have hmul : |eCoeff r| * (s ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) ≤ |eCoeff r| * (1 / ((r + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsp (by positivity)) (abs_nonneg _)
    linarith [show |eCoeff r| * (1 / ((r + 1 : ℕ) : ℝ)) = |eCoeff r| / ((r + 1 : ℕ) : ℝ) by ring]
  rcases le_total 0 u with hu0 | hu0
  · have h1 := intervalIntegral.abs_integral_le_integral_abs (f := G) (μ := volume) hu0
    have h2 : ∫ t in (0 : ℝ)..u, |G t| ≤ ∫ t in (0 : ℝ)..u, B t :=
      intervalIntegral.integral_mono_on hu0 (hcontG.abs.intervalIntegrable) hBint
        (fun t ht => hGbnd t (by rwa [Set.uIcc_of_le hu0]))
    exact (h1.trans h2).trans (hB_eval u hu0 (by rw [abs_of_nonneg hu0] at hu; exact hu))
  · rw [intervalIntegral.integral_symm u 0, abs_neg]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := G) (μ := volume) hu0
    have h2 : ∫ t in u..(0 : ℝ), |G t| ≤ ∫ t in u..(0 : ℝ), B t :=
      intervalIntegral.integral_mono_on hu0 (hcontG.abs.intervalIntegrable).symm hBint.symm
        (fun t ht => hGbnd t (by rw [Set.uIcc_of_ge hu0]; exact ht))
    have hsymm : ∫ t in u..(0 : ℝ), B t = ∫ t in (0 : ℝ)..(-u), B t := by
      have h := intervalIntegral.integral_comp_neg (f := B) (a := 0) (b := -u)
      have hBeven : ∀ x, B (-x) = B x := fun x => by dsimp only [B]; simp [abs_neg]
      simp_rw [hBeven, neg_zero, neg_neg] at h
      exact h.symm
    rw [hsymm] at h2
    exact (h1.trans h2).trans (hB_eval (-u) (by linarith) (by rw [abs_of_nonpos hu0] at hu; exact hu))

end Trace86.Fmm


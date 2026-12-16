module

public import Trace86.FmmNatFastSound3
public import Trace86.FmmPanelSound5
import Trace86.FmmPolyAbsorbSound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_add_eq_zero_iff6 {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma list_eq_14 {α : Type*} {l : List α} (h : l.length = 14) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | nil => simp at h | cons x8 l =>
  cases l with | nil => simp at h | cons x9 l =>
  cases l with | nil => simp at h | cons x10 l =>
  cases l with | nil => simp at h | cons x11 l =>
  cases l with | nil => simp at h | cons x12 l =>
  cases l with | nil => simp at h | cons x13 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, rfl⟩

private lemma c0_term_shift_spec {k fk dk Q qkd m r : ℕ} {v : ℝ}
    (hk : 0 < k) (hfk : 0 < fk) (hdk : dk = k * fk) (hqkd : qkd = Q * dk)
    (hqge : 2 * MA_M2L ≤ qkd) (hr : r ≤ MA_M2L)
    (habs : |(S : ℝ) * ((fk : ℝ) * v) - (((m : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤ (r : ℝ)) :
    (((Nat.div (Nat.sub (Nat.add m qkd) (Nat.add MA_M2L r)) dk : ℕ) : ℝ) - (Q : ℝ)) ≤ (S : ℝ) * (v / (k : ℝ)) ∧
    (S : ℝ) * (v / (k : ℝ)) ≤ (((Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add m qkd) r) MA_M2L) (dk - 1)) dk : ℕ) : ℝ) - (Q : ℝ)) := by
  have hdkPos : 0 < dk := by rw [hdk]; exact Nat.mul_pos hk hfk
  have hdkR : (0 : ℝ) < (dk : ℝ) := by exact_mod_cast hdkPos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hge1 : MA_M2L + r ≤ m + Q * dk := by rw [← hqkd]; omega
  have hge2 : MA_M2L ≤ (m + r) + Q * dk := by rw [← hqkd]; omega
  have hloS := nat_div_lo_shift (pos := m) (negR := MA_M2L + r) (d := dk) (Q := Q) hdkPos hge1
  have hhiS := nat_div_hi_shift (posR := m + r) (neg := MA_M2L) (d := dk) (Q := Q) hdkPos hge2
  have hdk_cast : (dk : ℝ) = (k : ℝ) * (fk : ℝ) := by rw [hdk]; push_cast; rfl
  have hrew : (S : ℝ) * (v / (k : ℝ)) * (dk : ℝ) = (S : ℝ) * ((fk : ℝ) * v) := by
    rw [hdk_cast]; field_simp [hkR.ne']
  have h1 := (abs_le.mp habs).1; have h2 := (abs_le.mp habs).2
  have hmid_lo : (((m : ℤ) - ((MA_M2L + r : ℕ) : ℤ) : ℤ) : ℝ) / (dk : ℝ) ≤ (S : ℝ) * (v / (k : ℝ)) := by
    rw [div_le_iff₀ hdkR, hrew]; push_cast at h1 ⊢; linarith
  have hmid_hi : (S : ℝ) * (v / (k : ℝ)) ≤ ((((m + r : ℕ) : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ) / (dk : ℝ) := by
    rw [le_div_iff₀ hdkR, hrew]; push_cast at h2 ⊢; linarith
  constructor
  · exact le_trans (by change (((m + qkd - (MA_M2L + r)) / dk : ℕ) : ℝ) - (Q : ℝ) ≤ _; rw [hqkd]; exact hloS) hmid_lo
  · refine le_trans hmid_hi ?_
    have heq : m + qkd + r - MA_M2L = (m + r) + Q * dk - MA_M2L := by rw [hqkd]; omega
    change _ ≤ (((m + qkd + r - MA_M2L + (dk - 1)) / dk : ℕ) : ℝ) - (Q : ℝ)
    rw [heq]; exact hhiS

private lemma sum14_alt_bounds6
    {l1 h1 x1 l2 h2 x2 l3 h3 x3 l4 h4 x4 l5 h5 x5 l6 h6 x6 l7 h7 x7
     l8 h8 x8 l9 h9 x9 l10 h10 x10 l11 h11 x11 l12 h12 x12 l13 h13 x13 l14 h14 x14 : ℝ}
    (t1 : l1 ≤ x1 ∧ x1 ≤ h1) (t2 : l2 ≤ x2 ∧ x2 ≤ h2) (t3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (t4 : l4 ≤ x4 ∧ x4 ≤ h4) (t5 : l5 ≤ x5 ∧ x5 ≤ h5) (t6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (t7 : l7 ≤ x7 ∧ x7 ≤ h7) (t8 : l8 ≤ x8 ∧ x8 ≤ h8) (t9 : l9 ≤ x9 ∧ x9 ≤ h9)
    (t10 : l10 ≤ x10 ∧ x10 ≤ h10) (t11 : l11 ≤ x11 ∧ x11 ≤ h11) (t12 : l12 ≤ x12 ∧ x12 ≤ h12)
    (t13 : l13 ≤ x13 ∧ x13 ≤ h13) (t14 : l14 ≤ x14 ∧ x14 ≤ h14) :
    (l1 + l3 + l5 + l7 + l9 + l11 + l13) - (h2 + h4 + h6 + h8 + h10 + h12 + h14) ≤
      x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8 + x9 - x10 + x11 - x12 + x13 - x14 ∧
    x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8 + x9 - x10 + x11 - x12 + x13 - x14 ≤
      (h1 + h3 + h5 + h7 + h9 + h11 + h13) - (l2 + l4 + l6 + l8 + l10 + l12 + l14) := by
  constructor
  · linarith [t1.1, t2.2, t3.1, t4.2, t5.1, t6.2, t7.1, t8.2, t9.1, t10.2, t11.1, t12.2, t13.1, t14.2]
  · linarith [t1.2, t2.1, t3.2, t4.1, t5.2, t6.1, t7.2, t8.1, t9.2, t10.1, t11.2, t12.1, t13.2, t14.1]

private lemma c0_dm1_ok :
    (87178291200 - 1 = 87178291199) ∧ (43589145600 - 1 = 43589145599) ∧
    (14529715200 - 1 = 14529715199) ∧ (3632428800 - 1 = 3632428799) ∧
    (726485760 - 1 = 726485759) ∧ (121080960 - 1 = 121080959) ∧
    (17297280 - 1 = 17297279) ∧ (2162160 - 1 = 2162159) ∧
    (240240 - 1 = 240239) ∧ (24024 - 1 = 24023) ∧
    (2184 - 1 = 2183) ∧ (182 - 1 = 181) ∧ (14 - 1 = 13) := by decide

private lemma c0_consts_ok :
    (87178291200 = 1 * f14List.getD 1 0 ∧ 11417981541647679048466287755595961207934976000 = 130972761503814369883706641815846480 * 87178291200 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961207934976000) ∧
    (87178291200 = 2 * f14List.getD 2 0 ∧ 11417981541647679048466287755595961207934976000 = 130972761503814369883706641815846480 * 87178291200 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961207934976000) ∧
    (43589145600 = 3 * f14List.getD 3 0 ∧ 11417981541647679048466287755595961164345830400 = 261945523007628739767413283631692959 * 43589145600 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961164345830400) ∧
    (14529715200 = 4 * f14List.getD 4 0 ∧ 11417981541647679048466287755595961106226969600 = 785836569022886219302239850895078873 * 14529715200 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961106226969600) ∧
    (3632428800 = 5 * f14List.getD 5 0 ∧ 11417981541647679048466287755595961095329683200 = 3143346276091544877208959403580315489 * 3632428800 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961095329683200) ∧
    (726485760 = 6 * f14List.getD 6 0 ∧ 11417981541647679048466287755595961092423740160 = 15716731380457724386044797017901577441 * 726485760 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961092423740160) ∧
    (121080960 = 7 * f14List.getD 7 0 ∧ 11417981541647679048466287755595961091212930560 = 94300388282746346316268782107409464636 * 121080960 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091212930560) ∧
    (17297280 = 8 * f14List.getD 8 0 ∧ 11417981541647679048466287755595961091091849600 = 660102717979224424213881474751866252445 * 17297280 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091091849600) ∧
    (2162160 = 9 * f14List.getD 9 0 ∧ 11417981541647679048466287755595961091065903680 = 5280821743833795393711051798014930019548 * 2162160 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091065903680) ∧
    (240240 = 10 * f14List.getD 10 0 ∧ 11417981541647679048466287755595961091062300080 = 47527395694504158543399466182134370175917 * 240240 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091062300080) ∧
    (24024 = 11 * f14List.getD 11 0 ∧ 11417981541647679048466287755595961091062011792 = 475273956945041585433994661821343701759158 * 24024 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091062011792) ∧
    (2184 = 12 * f14List.getD 12 0 ∧ 11417981541647679048466287755595961091061976848 = 5228013526395457439773941280034780719350722 * 2184 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091061976848) ∧
    (182 = 13 * f14List.getD 13 0 ∧ 11417981541647679048466287755595961091061973208 = 62736162316745489277287295360417368632208644 * 182 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091061973208) ∧
    (14 = 14 * f14List.getD 14 0 ∧ 11417981541647679048466287755595961091061973012 = 815570110117691360604734839685425792218712358 * 14 ∧ 2 * MA_M2L ≤ 11417981541647679048466287755595961091061973012) ∧
    63216814932087208007449304202898163701306914 = 130972761503814369883706641815846480 + 261945523007628739767413283631692959 + 3143346276091544877208959403580315489 + 94300388282746346316268782107409464636 + 5280821743833795393711051798014930019548 + 475273956945041585433994661821343701759158 + 62736162316745489277287295360417368632208644 ∧
    820846327776040012411901369543860969786994236 = 130972761503814369883706641815846480 + 785836569022886219302239850895078873 + 15716731380457724386044797017901577441 + 660102717979224424213881474751866252445 + 47527395694504158543399466182134370175917 + 5228013526395457439773941280034780719350722 + 815570110117691360604734839685425792218712358 := by
  decide

private lemma panel_mr_wrap_even (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p fx : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |fx * p ^ i * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ((if neg then -p else p) ^ i * fx)) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, _, h4⟩ := h
  refine ⟨h1, h2, ?_⟩; rw [hc, hi, signed_pow_even, ← hi]; convert h4 using 2; ring

private lemma panel_mr_wrap_odd (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p fx : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k + 1)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |fx * (if neg then -(p ^ i) else p ^ i) * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ((if neg then -p else p) ^ i * fx)) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, _, h4⟩ := h
  refine ⟨h1, h2, ?_⟩; rw [hc, hi, signed_pow_odd, ← hi]; convert h4 using 2; ring

theorem pack14PanelM2L_spec {bLo bHi : ℕ} {negB : Bool} {MB : List Iv} {b : ℝ} {fm : ℕ → ℝ}
    {pv prv cLP cLN cHP cHN : ℕ} {sAs : List ℕ}
    (hMLen : MB.length = 15) (hfm : ∀ i < 15, InIv (fm i) (MB.getD i ivZero))
    (hb0 : 0 ≤ b) (hbLo : (bLo : ℝ) / S ≤ b) (hbHi : b ≤ (bHi : ℝ) / S)
    (heq : pack14PanelM2L bLo bHi negB MB = (0, pv, prv, cLP, cLN, cHP, cHN, sAs)) :
    let bs : ℝ := if negB then -b else b
    let c0ser : ℝ := ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (bs ^ (k + 1) * fm (k + 1))
    ∃ (mA rA : List ℕ),
      mA.length = 14 ∧ rA.length = 14 ∧
      pv = packBase B_M2L mA ∧ prv = packBase B_M2L rA ∧
      sAs.length = 14 ∧
      (∀ m < 14, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0) ∧
      (∀ t < 14, mA.getD t 0 ≤ 2 * MA_M2L ∧ rA.getD t 0 ≤ MA_M2L ∧
        |(S : ℝ) * ((f14List.getD t 0 : ℝ) * (bs ^ t * fm t)) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤ (rA.getD t 0 : ℝ)) ∧
      ((cLP : ℝ) + (820846327776040012411901369543860969786994236 : ℝ)) - ((cLN : ℝ) + (63216814932087208007449304202898163701306914 : ℝ)) ≤ (S : ℝ) * c0ser ∧
      (S : ℝ) * c0ser ≤ ((cHP : ℝ) + (820846327776040012411901369543860969786994236 : ℝ)) - ((cHN : ℝ) + (63216814932087208007449304202898163701306914 : ℝ)) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, rfl⟩ := list_eq_15 hMLen
  delta pack14PanelM2L at heq
  dsimp (config := { zeta := false }) only at heq
  extract_lets bl0 bl1 bh1 bl2 bh2 bl3 bh3 bl4 bh4 bl5 bh5 bl6 bh6 bl7 bh7 bl8 bh8 bl9 bh9
    bl10 bh10 bl11 bh11 bl12 bh12 bl13 bh13 bl14 bh14
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 bad at heq
  injection heq with hbad hrest; injection hrest with hpv hrest; injection hrest with hprv hrest
  injection hrest with hcLP hrest; injection hrest with hcLN hrest; injection hrest with hcHP hrest
  injection hrest with hcHN hsAs
  subst hpv hprv hcLP hcLN hcHP hcHN hsAs
  have hl0 : (bl0 : ℝ) / S ≤ b ^ 0 := nat_pow_0_lo b; have hh0 : b ^ 0 ≤ (bl0 : ℝ) / S := nat_pow_0_hi b
  clear_value bl0
  have hl1 : (bl1 : ℝ) / S ≤ b ^ 1 := nat_pow_step_lo hbLo hl0; have hh1 : b ^ 1 ≤ (bh1 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh0
  have hl2 : (bl2 : ℝ) / S ≤ b ^ 2 := nat_pow_step_lo hbLo hl1; have hh2 : b ^ 2 ≤ (bh2 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh1
  have hl3 : (bl3 : ℝ) / S ≤ b ^ 3 := nat_pow_step_lo hbLo hl2; have hh3 : b ^ 3 ≤ (bh3 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh2
  have hl4 : (bl4 : ℝ) / S ≤ b ^ 4 := nat_pow_step_lo hbLo hl3; have hh4 : b ^ 4 ≤ (bh4 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh3
  have hl5 : (bl5 : ℝ) / S ≤ b ^ 5 := nat_pow_step_lo hbLo hl4; have hh5 : b ^ 5 ≤ (bh5 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh4
  have hl6 : (bl6 : ℝ) / S ≤ b ^ 6 := nat_pow_step_lo hbLo hl5; have hh6 : b ^ 6 ≤ (bh6 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh5
  have hl7 : (bl7 : ℝ) / S ≤ b ^ 7 := nat_pow_step_lo hbLo hl6; have hh7 : b ^ 7 ≤ (bh7 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh6
  have hl8 : (bl8 : ℝ) / S ≤ b ^ 8 := nat_pow_step_lo hbLo hl7; have hh8 : b ^ 8 ≤ (bh8 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh7
  have hl9 : (bl9 : ℝ) / S ≤ b ^ 9 := nat_pow_step_lo hbLo hl8; have hh9 : b ^ 9 ≤ (bh9 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh8
  have hl10 : (bl10 : ℝ) / S ≤ b ^ 10 := nat_pow_step_lo hbLo hl9; have hh10 : b ^ 10 ≤ (bh10 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh9
  have hl11 : (bl11 : ℝ) / S ≤ b ^ 11 := nat_pow_step_lo hbLo hl10; have hh11 : b ^ 11 ≤ (bh11 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh10
  have hl12 : (bl12 : ℝ) / S ≤ b ^ 12 := nat_pow_step_lo hbLo hl11; have hh12 : b ^ 12 ≤ (bh12 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh11
  have hl13 : (bl13 : ℝ) / S ≤ b ^ 13 := nat_pow_step_lo hbLo hl12; have hh13 : b ^ 13 ≤ (bh13 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh12
  have hl14 : (bl14 : ℝ) / S ≤ b ^ 14 := nat_pow_step_lo hbLo hl13; have hh14 : b ^ 14 ≤ (bh14 : ℝ) / S := nat_pow_step_hi hb0 hbHi hh13
  have hbd0 : q0.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd1 : q1.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd2 : q2.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd3 : q3.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd4 : q4.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd5 : q5.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd6 : q6.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd7 : q7.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd8 : q8.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd9 : q9.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd10 : q10.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd11 : q11.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd12 : q12.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd13 : q13.1 = 0 := (nat_add_eq_zero_iff6 hbad).1; have hbad := (nat_add_eq_zero_iff6 hbad).2
  have hbd14 : q14.1 = 0 := hbad
  have hq0 := panel_mr_wrap_even q0 (i := 0) (k := 0) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 0 (by omega)) (pow_nonneg hb0 0) hl0 hh0 hbd0)
  have hq1 := panel_mr_wrap_odd q1 (i := 1) (k := 0) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 1 (by omega)) (pow_nonneg hb0 1) hl1 hh1 hbd1)
  have hq2 := panel_mr_wrap_even q2 (i := 2) (k := 1) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 2 (by omega)) (pow_nonneg hb0 2) hl2 hh2 hbd2)
  have hq3 := panel_mr_wrap_odd q3 (i := 3) (k := 1) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 3 (by omega)) (pow_nonneg hb0 3) hl3 hh3 hbd3)
  have hq4 := panel_mr_wrap_even q4 (i := 4) (k := 2) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 4 (by omega)) (pow_nonneg hb0 4) hl4 hh4 hbd4)
  have hq5 := panel_mr_wrap_odd q5 (i := 5) (k := 2) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 5 (by omega)) (pow_nonneg hb0 5) hl5 hh5 hbd5)
  have hq6 := panel_mr_wrap_even q6 (i := 6) (k := 3) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 6 (by omega)) (pow_nonneg hb0 6) hl6 hh6 hbd6)
  have hq7 := panel_mr_wrap_odd q7 (i := 7) (k := 3) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 7 (by omega)) (pow_nonneg hb0 7) hl7 hh7 hbd7)
  have hq8 := panel_mr_wrap_even q8 (i := 8) (k := 4) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 8 (by omega)) (pow_nonneg hb0 8) hl8 hh8 hbd8)
  have hq9 := panel_mr_wrap_odd q9 (i := 9) (k := 4) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 9 (by omega)) (pow_nonneg hb0 9) hl9 hh9 hbd9)
  have hq10 := panel_mr_wrap_even q10 (i := 10) (k := 5) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 10 (by omega)) (pow_nonneg hb0 10) hl10 hh10 hbd10)
  have hq11 := panel_mr_wrap_odd q11 (i := 11) (k := 5) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 11 (by omega)) (pow_nonneg hb0 11) hl11 hh11 hbd11)
  have hq12 := panel_mr_wrap_even q12 (i := 12) (k := 6) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 12 (by omega)) (pow_nonneg hb0 12) hl12 hh12 hbd12)
  have hq13 := panel_mr_wrap_odd q13 (i := 13) (k := 6) (neg := negB) rfl rfl (ivMulNatMR_spec (hfm 13 (by omega)) (pow_nonneg hb0 13) hl13 hh13 hbd13)
  have hq14 := panel_mr_wrap_even q14 (i := 14) (k := 7) (neg := negB) rfl rfl (ivMulNatPosMR_spec (hfm 14 (by omega)) (pow_nonneg hb0 14) hl14 hh14 hbd14)
  clear_value bl1 bh1 bl2 bh2 bl3 bh3 bl4 bh4 bl5 bh5 bl6 bh6 bl7 bh7 bl8 bh8 bl9 bh9
    bl10 bh10 bl11 bh11 bl12 bh12 bl13 bh13 bl14 bh14
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 bad
  have hcc := c0_consts_ok
  have hfkPos : ∀ k, 1 ≤ k → k ≤ 14 → 0 < f14List.getD k 0 := fun k hk1 hk2 => by
    match k with | 1|2|3|4|5|6|7|8|9|10|11|12|13|14 => decide | 0 => omega | n + 15 => omega
  have hc1 := c0_term_shift_spec (k := 1) (fk := f14List.getD 1 0) (dk := 87178291200) (Q := 130972761503814369883706641815846480) (qkd := 11417981541647679048466287755595961207934976000)
    (by omega) (hfkPos 1 (by omega) (by omega)) hcc.1.1 hcc.1.2.1 hcc.1.2.2 hq1.2.1 hq1.2.2
  have hc2 := c0_term_shift_spec (k := 2) (fk := f14List.getD 2 0) (dk := 87178291200) (Q := 130972761503814369883706641815846480) (qkd := 11417981541647679048466287755595961207934976000)
    (by omega) (hfkPos 2 (by omega) (by omega)) hcc.2.1.1 hcc.2.1.2.1 hcc.2.1.2.2 hq2.2.1 hq2.2.2
  have hc3 := c0_term_shift_spec (k := 3) (fk := f14List.getD 3 0) (dk := 43589145600) (Q := 261945523007628739767413283631692959) (qkd := 11417981541647679048466287755595961164345830400)
    (by omega) (hfkPos 3 (by omega) (by omega)) hcc.2.2.1.1 hcc.2.2.1.2.1 hcc.2.2.1.2.2 hq3.2.1 hq3.2.2
  have hc4 := c0_term_shift_spec (k := 4) (fk := f14List.getD 4 0) (dk := 14529715200) (Q := 785836569022886219302239850895078873) (qkd := 11417981541647679048466287755595961106226969600)
    (by omega) (hfkPos 4 (by omega) (by omega)) hcc.2.2.2.1.1 hcc.2.2.2.1.2.1 hcc.2.2.2.1.2.2 hq4.2.1 hq4.2.2
  have hc5 := c0_term_shift_spec (k := 5) (fk := f14List.getD 5 0) (dk := 3632428800) (Q := 3143346276091544877208959403580315489) (qkd := 11417981541647679048466287755595961095329683200)
    (by omega) (hfkPos 5 (by omega) (by omega)) hcc.2.2.2.2.1.1 hcc.2.2.2.2.1.2.1 hcc.2.2.2.2.1.2.2 hq5.2.1 hq5.2.2
  have hc6 := c0_term_shift_spec (k := 6) (fk := f14List.getD 6 0) (dk := 726485760) (Q := 15716731380457724386044797017901577441) (qkd := 11417981541647679048466287755595961092423740160)
    (by omega) (hfkPos 6 (by omega) (by omega)) hcc.2.2.2.2.2.1.1 hcc.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.1.2.2 hq6.2.1 hq6.2.2
  have hc7 := c0_term_shift_spec (k := 7) (fk := f14List.getD 7 0) (dk := 121080960) (Q := 94300388282746346316268782107409464636) (qkd := 11417981541647679048466287755595961091212930560)
    (by omega) (hfkPos 7 (by omega) (by omega)) hcc.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.1.2.2 hq7.2.1 hq7.2.2
  have hc8 := c0_term_shift_spec (k := 8) (fk := f14List.getD 8 0) (dk := 17297280) (Q := 660102717979224424213881474751866252445) (qkd := 11417981541647679048466287755595961091091849600)
    (by omega) (hfkPos 8 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.1.2.2 hq8.2.1 hq8.2.2
  have hc9 := c0_term_shift_spec (k := 9) (fk := f14List.getD 9 0) (dk := 2162160) (Q := 5280821743833795393711051798014930019548) (qkd := 11417981541647679048466287755595961091065903680)
    (by omega) (hfkPos 9 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.1.2.2 hq9.2.1 hq9.2.2
  have hc10 := c0_term_shift_spec (k := 10) (fk := f14List.getD 10 0) (dk := 240240) (Q := 47527395694504158543399466182134370175917) (qkd := 11417981541647679048466287755595961091062300080)
    (by omega) (hfkPos 10 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.2.1.2.2 hq10.2.1 hq10.2.2
  have hc11 := c0_term_shift_spec (k := 11) (fk := f14List.getD 11 0) (dk := 24024) (Q := 475273956945041585433994661821343701759158) (qkd := 11417981541647679048466287755595961091062011792)
    (by omega) (hfkPos 11 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.2.2.1.2.2 hq11.2.1 hq11.2.2
  have hc12 := c0_term_shift_spec (k := 12) (fk := f14List.getD 12 0) (dk := 2184) (Q := 5228013526395457439773941280034780719350722) (qkd := 11417981541647679048466287755595961091061976848)
    (by omega) (hfkPos 12 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.2.2.2.1.2.2 hq12.2.1 hq12.2.2
  have hc13 := c0_term_shift_spec (k := 13) (fk := f14List.getD 13 0) (dk := 182) (Q := 62736162316745489277287295360417368632208644) (qkd := 11417981541647679048466287755595961091061973208)
    (by omega) (hfkPos 13 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 hq13.2.1 hq13.2.2
  have hc14 := c0_term_shift_spec (k := 14) (fk := f14List.getD 14 0) (dk := 14) (Q := 815570110117691360604734839685425792218712358) (qkd := 11417981541647679048466287755595961091061973012)
    (by omega) (hfkPos 14 (by omega) (by omega)) hcc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hcc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 hcc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 hq14.2.1 hq14.2.2
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1],
          [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q5.2.2.1, q6.2.2.1, q7.2.2.1, q8.2.2.1, q9.2.2.1, q10.2.2.1, q11.2.2.1, q12.2.2.1, q13.2.2.1],
          rfl, rfl, packBase_horner14 .., packBase_horner14 .., rfl, ?_, ?_, ?_⟩
  · intro m hm
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ]; rfl
    | n + 14 => omega
  · intro t ht
    match t with
    | 0 => exact hq0
    | 1 => exact hq1
    | 2 => exact hq2
    | 3 => exact hq3
    | 4 => exact hq4
    | 5 => exact hq5
    | 6 => exact hq6
    | 7 => exact hq7
    | 8 => exact hq8
    | 9 => exact hq9
    | 10 => exact hq10
    | 11 => exact hq11
    | 12 => exact hq12
    | 13 => exact hq13
    | n + 14 => omega
  · have hser : (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((if negB then -b else b) ^ (k + 1) * fm (k + 1))) =
        ((if negB then -b else b) ^ 1 * fm 1) / (1 : ℝ) - ((if negB then -b else b) ^ 2 * fm 2) / (2 : ℝ) + ((if negB then -b else b) ^ 3 * fm 3) / (3 : ℝ) - ((if negB then -b else b) ^ 4 * fm 4) / (4 : ℝ) + ((if negB then -b else b) ^ 5 * fm 5) / (5 : ℝ) - ((if negB then -b else b) ^ 6 * fm 6) / (6 : ℝ) + ((if negB then -b else b) ^ 7 * fm 7) / (7 : ℝ) - ((if negB then -b else b) ^ 8 * fm 8) / (8 : ℝ) + ((if negB then -b else b) ^ 9 * fm 9) / (9 : ℝ) - ((if negB then -b else b) ^ 10 * fm 10) / (10 : ℝ) + ((if negB then -b else b) ^ 11 * fm 11) / (11 : ℝ) - ((if negB then -b else b) ^ 12 * fm 12) / (12 : ℝ) + ((if negB then -b else b) ^ 13 * fm 13) / (13 : ℝ) - ((if negB then -b else b) ^ 14 * fm 14) / (14 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    have hqp : (63216814932087208007449304202898163701306914 : ℝ) = (130972761503814369883706641815846480 : ℝ) + (261945523007628739767413283631692959 : ℝ) + (3143346276091544877208959403580315489 : ℝ) + (94300388282746346316268782107409464636 : ℝ) + (5280821743833795393711051798014930019548 : ℝ) + (475273956945041585433994661821343701759158 : ℝ) + (62736162316745489277287295360417368632208644 : ℝ) := by norm_num
    have hqn : (820846327776040012411901369543860969786994236 : ℝ) = (130972761503814369883706641815846480 : ℝ) + (785836569022886219302239850895078873 : ℝ) + (15716731380457724386044797017901577441 : ℝ) + (660102717979224424213881474751866252445 : ℝ) + (47527395694504158543399466182134370175917 : ℝ) + (5228013526395457439773941280034780719350722 : ℝ) + (815570110117691360604734839685425792218712358 : ℝ) := by norm_num
    have hcomb := sum14_alt_bounds6 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14
    dsimp (config := { zetaDelta := true }) only
    rw [hser]
    have hdm1 := c0_dm1_ok
    simp only [nat_add_eq, Nat.zero_add, Nat.cast_add, hdm1, Nat.cast_ofNat, Nat.cast_one] at hcomb ⊢
    have hSdist : (S : ℝ) * (((if negB then -b else b) ^ 1 * fm 1) / (1 : ℝ) - ((if negB then -b else b) ^ 2 * fm 2) / (2 : ℝ) + ((if negB then -b else b) ^ 3 * fm 3) / (3 : ℝ) - ((if negB then -b else b) ^ 4 * fm 4) / (4 : ℝ) + ((if negB then -b else b) ^ 5 * fm 5) / (5 : ℝ) - ((if negB then -b else b) ^ 6 * fm 6) / (6 : ℝ) + ((if negB then -b else b) ^ 7 * fm 7) / (7 : ℝ) - ((if negB then -b else b) ^ 8 * fm 8) / (8 : ℝ) + ((if negB then -b else b) ^ 9 * fm 9) / (9 : ℝ) - ((if negB then -b else b) ^ 10 * fm 10) / (10 : ℝ) + ((if negB then -b else b) ^ 11 * fm 11) / (11 : ℝ) - ((if negB then -b else b) ^ 12 * fm 12) / (12 : ℝ) + ((if negB then -b else b) ^ 13 * fm 13) / (13 : ℝ) - ((if negB then -b else b) ^ 14 * fm 14) / (14 : ℝ)) =
        (S : ℝ) * ((if negB then -b else b) ^ 1 * fm 1 / 1) - (S : ℝ) * ((if negB then -b else b) ^ 2 * fm 2 / 2) + (S : ℝ) * ((if negB then -b else b) ^ 3 * fm 3 / 3) - (S : ℝ) * ((if negB then -b else b) ^ 4 * fm 4 / 4) + (S : ℝ) * ((if negB then -b else b) ^ 5 * fm 5 / 5) - (S : ℝ) * ((if negB then -b else b) ^ 6 * fm 6 / 6) + (S : ℝ) * ((if negB then -b else b) ^ 7 * fm 7 / 7) - (S : ℝ) * ((if negB then -b else b) ^ 8 * fm 8 / 8) + (S : ℝ) * ((if negB then -b else b) ^ 9 * fm 9 / 9) - (S : ℝ) * ((if negB then -b else b) ^ 10 * fm 10 / 10) + (S : ℝ) * ((if negB then -b else b) ^ 11 * fm 11 / 11) - (S : ℝ) * ((if negB then -b else b) ^ 12 * fm 12 / 12) + (S : ℝ) * ((if negB then -b else b) ^ 13 * fm 13 / 13) - (S : ℝ) * ((if negB then -b else b) ^ 14 * fm 14 / 14) := by ring
    rw [hSdist]
    exact ⟨le_trans (le_of_eq (by rw [hqp, hqn]; ring)) hcomb.1,
           le_trans hcomb.2 (le_of_eq (by rw [hqp, hqn]; ring))⟩

private def m2lKNat : List ℕ := m2lK.map fun x => (x + MBI_M2L).toNat
private def m2lPBNat : List ℕ := [10952848384, 28611719168, 45751671552, 62935169536, 80114675840, 97294585344, 114474449488, 131654319392, 148834188456, 166014057664, 183193926842, 200373796028, 217553665211, 234733534396]

private lemma m2l_fast_const_ok :
    m2lPacked = packBase B_M2L m2lKNat ∧
    m2lAbsPacked = packBase B_M2L m2lAbsK ∧
    0 < B_M2L ∧ 14 * ((2 * MA_M2L) * (2 * MB_M2L)) < B_M2L ∧
    14 * (MA_M2L * MB_M2L) < B_M2L ∧ MAMB_M2L = MA_M2L * MB_M2L ∧
    m2lKNat.length = 14 ∧ m2lAbsK.length = 14 ∧ m2lDens.length = 14 ∧
    (List.range 14).all (fun u =>
      decide (m2lKNat.getD u 0 ≤ 2 * MB_M2L) &&
      decide (m2lAbsK.getD u 0 ≤ MB_M2L) &&
      ((m2lKNat.getD u 0 : ℤ) - (MB_M2L : ℤ) == m2lK.getD u 0) &&
      (m2lAbsK.getD u 0 == (m2lK.getD u 0).natAbs)) = true ∧
    (List.range 14).all (fun m =>
      (m2lPBNat.getD m 0 == (List.range (m + 1)).foldl (fun a u => a + m2lKNat.getD u 0) 0) &&
      decide (0 < m2lDens.getD m 0) &&
      (List.range (m + 1)).all (fun t =>
        let j := 14 - m; let k := j + t
        (f14List.getD t 0 : ℤ) * m2lK.getD (m - t) 0 ==
          (-1 : ℤ) ^ (k - 1) * ((Nat.choose k j * (m2lDens.getD m 0 / k) : ℕ) : ℤ) &&
        (k * (m2lDens.getD m 0 / k) == m2lDens.getD m 0))) = true := by
  decide +kernel

private lemma foldl_range_add_eq_sum6 (f : ℕ → ℕ) :
    ∀ n a : ℕ, (List.range n).foldl (fun acc u => acc + f u) a = a + ∑ u ∈ Finset.range n, f u
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_add_eq_sum6 f n a, Finset.sum_range_succ]; omega

private lemma natConvCoeff_le_mul6 {as bs : List ℕ} {n MA MB k : ℕ}
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB) :
    natConvCoeff as bs k ≤ n * (MA * MB) := by
  unfold natConvCoeff; rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi; have hin : i < n := Finset.mem_range.mp hi
    by_cases h : i ≤ k ∧ k - i < n
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]; exact Nat.mul_le_mul (haM i hin) (hbM (k - i) h.2)
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr h.2)
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; have hjn := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
  exact (Finset.sum_le_sum h1).trans (by simp [Finset.sum_const])

private lemma packBase_mul_extract6 {B n MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : n * (MA * MB) < B)
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < n) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul6 ha hb haM hbM) hBound) (by omega)

theorem unpack14PanelAdd_spec {aLo aHi : ℕ} {negB : Bool} {mA rA sAs : List ℕ} {r0 : Iv}
    {Ltail res : List Iv} {a : ℝ} {fL fb : ℕ → ℝ} {c0Val : ℝ}
    (hmA : mA.length = 14) (hrA : rA.length = 14) (hsALen : sAs.length = 14) (hLtLen : Ltail.length = 14)
    (ha0 : 0 ≤ a) (haLo : (aLo : ℝ) / S ≤ a) (haHi : a ≤ (aHi : ℝ) / S)
    (hsA : ∀ m < 14, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0)
    (hA : ∀ t < 14, mA.getD t 0 ≤ 2 * MA_M2L ∧ rA.getD t 0 ≤ MA_M2L ∧
      |(S : ℝ) * ((f14List.getD t 0 : ℝ) * fb t) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤ (rA.getD t 0 : ℝ))
    (hr0 : InIv c0Val r0)
    (hLtail : ∀ i < 14, InIv (fL (i + 1)) (Ltail.getD i ivZero))
    (hres : unpack14PanelAdd aLo aHi negB (Nat.mul (packBase B_M2L mA) m2lPacked)
              (Nat.mul (packBase B_M2L rA) m2lAbsPacked) sAs r0 Ltail = some res) :
    let αs : ℝ := if negB then a else -a
    res.length = 15 ∧ InIv c0Val (res.getD 0 ivZero) ∧
    ∀ j, 1 ≤ j → j ≤ 14 →
      InIv (fL j + (-2 : ℝ) * (αs ^ j * ∑ k ∈ Finset.Ico j 15,
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * fb (k - j))) (res.getD j ivZero) := by
  obtain ⟨hmPk, haPk, hBpos, hB1, hB2, hMM, hkL, hkaL, hdL, hKAll, hMAll⟩ := m2l_fast_const_ok
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, rfl⟩ := list_eq_14 hsALen
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, rfl⟩ := list_eq_14 hLtLen
  delta unpack14PanelAdd at hres; dsimp only at hres
  have hresEq := Option.some.inj hres
  rw [← hresEq]
  have hl1 : (aLo : ℝ) / S ≤ a ^ 1 := by simpa using haLo
  have hh1 : a ^ 1 ≤ (aHi : ℝ) / S := by simpa using haHi
  have hl2 := nat_pow_step_lo haLo hl1; have hh2 := nat_pow_step_hi ha0 haHi hh1
  have hl3 := nat_pow_step_lo haLo hl2; have hh3 := nat_pow_step_hi ha0 haHi hh2
  have hl4 := nat_pow_step_lo haLo hl3; have hh4 := nat_pow_step_hi ha0 haHi hh3
  have hl5 := nat_pow_step_lo haLo hl4; have hh5 := nat_pow_step_hi ha0 haHi hh4
  have hl6 := nat_pow_step_lo haLo hl5; have hh6 := nat_pow_step_hi ha0 haHi hh5
  have hl7 := nat_pow_step_lo haLo hl6; have hh7 := nat_pow_step_hi ha0 haHi hh6
  have hl8 := nat_pow_step_lo haLo hl7; have hh8 := nat_pow_step_hi ha0 haHi hh7
  have hl9 := nat_pow_step_lo haLo hl8; have hh9 := nat_pow_step_hi ha0 haHi hh8
  have hl10 := nat_pow_step_lo haLo hl9; have hh10 := nat_pow_step_hi ha0 haHi hh9
  have hl11 := nat_pow_step_lo haLo hl10; have hh11 := nat_pow_step_hi ha0 haHi hh10
  have hl12 := nat_pow_step_lo haLo hl11; have hh12 := nat_pow_step_hi ha0 haHi hh11
  have hl13 := nat_pow_step_lo haLo hl12; have hh13 := nat_pow_step_hi ha0 haHi hh12
  have hl14 := nat_pow_step_lo haLo hl13; have hh14 := nat_pow_step_hi ha0 haHi hh13
  have hstep : ∀ (m : ℕ) (hm : m < 14),
      InIv (∑ k ∈ Finset.Ico (14 - m) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (14 - m) : ℕ) : ℝ) * fb (k - (14 - m)))
        (natUnbiasIv MA_M2L MB_M2L MAMB_M2L (m + 1) (m2lDens.getD m 0)
          ((Nat.mul (packBase B_M2L mA) m2lPacked / B_M2L ^ m) % B_M2L)
          ([sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13].getD m 0)
          (m2lPBNat.getD m 0)
          ((Nat.mul (packBase B_M2L rA) m2lAbsPacked / B_M2L ^ m) % B_M2L)) := by
    intro m hm
    have hmChk := List.all_eq_true.mp hMAll m (List.mem_range.mpr hm)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmChk
    obtain ⟨⟨hPB, hdenPos⟩, hidAll⟩ := hmChk
    have hkBnd : ∀ u < 14, m2lKNat.getD u 0 ≤ 2 * MB_M2L ∧ (m2lKNat.getD u 0 : ℤ) - (MB_M2L : ℤ) = m2lK.getD u 0 ∧
        m2lAbsK.getD u 0 = (m2lK.getD u 0).natAbs ∧ m2lAbsK.getD u 0 ≤ MB_M2L := by
      intro u hu; have hku := List.all_eq_true.mp hKAll u (List.mem_range.mpr hu)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hku; exact ⟨hku.1.1.1, hku.1.2, hku.2, hku.1.1.2⟩
    have hPB_eq : m2lPBNat.getD m 0 = ∑ u ∈ Finset.range (m + 1), m2lKNat.getD u 0 := by
      rw [hPB, foldl_range_add_eq_sum6]; simp
    rw [hmPk, haPk,
        packBase_mul_extract6 hBpos hB1 hmA hkL (fun t ht => (hA t ht).1) (fun u hu => (hkBnd u hu).1) hm,
        packBase_mul_extract6 hBpos hB2 hrA hkaL (fun t ht => (hA t ht).2.1) (fun u hu => (hkBnd u hu).2.2.2) hm,
        hsA m hm, hPB_eq]
    apply natUnbiasIv_spec hdenPos
    rw [hMM, nat_biased_conv_unbias hm hmA hkL, natConvCoeff_prefix hrA hkaL hm]
    have herr := conv_err_bound (k := m)
      (fx := fun t => (S : ℝ) * ((f14List.getD t 0 : ℝ) * fb t))
      (fy := fun u => (m2lK.getD u 0 : ℝ))
      (mA := fun t => (mA.getD t 0 : ℤ) - (MA_M2L : ℤ))
      (mB := fun u => (m2lKNat.getD u 0 : ℤ) - (MB_M2L : ℤ))
      (rA := fun t => rA.getD t 0) (rB := fun _ => 0)
      (fun t ht => (hA t (by omega)).2.2)
      (fun u hu => by rw [(hkBnd u (by omega)).2.1]; simp)
    have hrad_eq : (∑ t ∈ Finset.range (m + 1), (rA.getD t 0 : ℝ) * ((((m2lKNat.getD (m - t) 0 : ℤ) - (MB_M2L : ℤ)).natAbs + 0 : ℕ) : ℝ)) +
        (∑ t ∈ Finset.range (m + 1), (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ)).natAbs : ℝ) * ((0 : ℕ) : ℝ)) =
        ((∑ t ∈ Finset.range (m + 1), rA.getD t 0 * m2lAbsK.getD (m - t) 0 : ℕ) : ℝ) := by
      simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : m - t < 14 := by have := Finset.mem_range.mp ht; omega
      rw [(hkBnd (m - t) htm).2.1, ← (hkBnd (m - t) htm).2.2.1]; push_cast; rfl
    have hsum_eq : ∑ t ∈ Finset.range (m + 1), ((S : ℝ) * ((f14List.getD t 0 : ℝ) * fb t)) * (m2lK.getD (m - t) 0 : ℝ) =
        (∑ k ∈ Finset.Ico (14 - m) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (14 - m) : ℕ) : ℝ) * fb (k - (14 - m))) *
          (S : ℝ) * (m2lDens.getD m 0 : ℝ) := by
      have hIco : ∑ k ∈ Finset.Ico (14 - m) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (14 - m) : ℕ) : ℝ) * fb (k - (14 - m)) =
          ∑ t ∈ Finset.range (m + 1), (-1 : ℝ) ^ (14 - m + t - 1) / ((14 - m + t : ℕ) : ℝ) * ((Nat.choose (14 - m + t) (14 - m) : ℕ) : ℝ) * fb t := by
        refine Finset.sum_bij (fun k _ => k - (14 - m)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ico] at hk1 hk2; omega
        · intro t ht; rw [Finset.mem_range] at ht; exact ⟨14 - m + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; simp only [show 14 - m + (k - (14 - m)) = k by omega]
      rw [hIco, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hid := List.all_eq_true.mp hidAll t (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, beq_iff_eq] at hid
      have hkPos : (0 : ℝ) < ((14 - m + t : ℕ) : ℝ) := by exact_mod_cast (show 0 < 14 - m + t by omega)
      have hR1 : (f14List.getD t 0 : ℝ) * (m2lK.getD (m - t) 0 : ℝ) =
          (-1 : ℝ) ^ (14 - m + t - 1) * (((Nat.choose (14 - m + t) (14 - m) : ℕ) : ℝ) * ((m2lDens.getD m 0 / (14 - m + t) : ℕ) : ℝ)) := by
        have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
      have hR2 : ((14 - m + t : ℕ) : ℝ) * ((m2lDens.getD m 0 / (14 - m + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) := by
        exact_mod_cast hid.2
      have hdiv_eq : ((m2lDens.getD m 0 / (14 - m + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) / ((14 - m + t : ℕ) : ℝ) := by
        rw [eq_div_iff hkPos.ne', mul_comm]; exact hR2
      rw [hdiv_eq] at hR1
      linear_combination (S : ℝ) * fb t * hR1
    rw [hsum_eq, hrad_eq] at herr
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using herr
  have hdiv_step : ∀ (x k : ℕ), Nat.div (x / B_M2L ^ k) B_M2L = x / B_M2L ^ (k + 1) := fun x k => by
    change (x / B_M2L ^ k) / B_M2L = x / B_M2L ^ (k + 1)
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hdiv_norm : ∀ (x : ℕ),
      (Nat.div x B_M2L = x / B_M2L ^ 1) ∧
      (Nat.div (x / B_M2L ^ 1) B_M2L = x / B_M2L ^ 2) ∧
      (Nat.div (x / B_M2L ^ 2) B_M2L = x / B_M2L ^ 3) ∧
      (Nat.div (x / B_M2L ^ 3) B_M2L = x / B_M2L ^ 4) ∧
      (Nat.div (x / B_M2L ^ 4) B_M2L = x / B_M2L ^ 5) ∧
      (Nat.div (x / B_M2L ^ 5) B_M2L = x / B_M2L ^ 6) ∧
      (Nat.div (x / B_M2L ^ 6) B_M2L = x / B_M2L ^ 7) ∧
      (Nat.div (x / B_M2L ^ 7) B_M2L = x / B_M2L ^ 8) ∧
      (Nat.div (x / B_M2L ^ 8) B_M2L = x / B_M2L ^ 9) ∧
      (Nat.div (x / B_M2L ^ 9) B_M2L = x / B_M2L ^ 10) ∧
      (Nat.div (x / B_M2L ^ 10) B_M2L = x / B_M2L ^ 11) ∧
      (Nat.div (x / B_M2L ^ 11) B_M2L = x / B_M2L ^ 12) ∧
      (Nat.div (x / B_M2L ^ 12) B_M2L = x / B_M2L ^ 13) := fun x => by
    refine ⟨by change x / B_M2L = x / B_M2L ^ 1; rw [pow_one],
      hdiv_step x 1, hdiv_step x 2, hdiv_step x 3, hdiv_step x 4, hdiv_step x 5, hdiv_step x 6,
      hdiv_step x 7, hdiv_step x 8, hdiv_step x 9, hdiv_step x 10, hdiv_step x 11, hdiv_step x 12⟩
  have hmod_norm : ∀ (x : ℕ), Nat.mod x B_M2L = x % B_M2L := fun _ => rfl
  have hneg2_even : ∀ (k : ℕ) (x : ℝ),
      2 * (if true then -(a ^ (2 * k)) else a ^ (2 * k)) * x = (-2 : ℝ) * ((if negB then a else -a) ^ (2 * k) * x) := fun k x => by
    cases negB <;> simp [pow_mul] <;> ring
  have hneg2_odd : ∀ (k : ℕ) (x : ℝ),
      2 * (if negB then -(a ^ (2 * k + 1)) else a ^ (2 * k + 1)) * x = (-2 : ℝ) * ((if negB then a else -a) ^ (2 * k + 1) * x) := fun k x => by
    cases negB <;> simp [pow_succ, pow_mul] <;> ring
  set pL0 := Nat.mul (packBase B_M2L mA) m2lPacked
  set pR0 := Nat.mul (packBase B_M2L rA) m2lAbsPacked
  refine ⟨rfl, hr0, fun j hj1 hj2 => ?_⟩
  match j with
  | 1 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 13 (by omega)) (pow_nonneg ha0 1) hl1 hh1
    rw [hneg2_odd 0] at hmul
    have hadd := InIv_add (by simpa using hLtail 0 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 2 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 12 (by omega)) (pow_nonneg ha0 2) hl2 hh2
    rw [hneg2_even 1] at hmul
    have hadd := InIv_add (by simpa using hLtail 1 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 3 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 11 (by omega)) (pow_nonneg ha0 3) hl3 hh3
    rw [hneg2_odd 1] at hmul
    have hadd := InIv_add (by simpa using hLtail 2 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 4 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 10 (by omega)) (pow_nonneg ha0 4) hl4 hh4
    rw [hneg2_even 2] at hmul
    have hadd := InIv_add (by simpa using hLtail 3 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 5 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 9 (by omega)) (pow_nonneg ha0 5) hl5 hh5
    rw [hneg2_odd 2] at hmul
    have hadd := InIv_add (by simpa using hLtail 4 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 6 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 8 (by omega)) (pow_nonneg ha0 6) hl6 hh6
    rw [hneg2_even 3] at hmul
    have hadd := InIv_add (by simpa using hLtail 5 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 7 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 7 (by omega)) (pow_nonneg ha0 7) hl7 hh7
    rw [hneg2_odd 3] at hmul
    have hadd := InIv_add (by simpa using hLtail 6 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 8 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 6 (by omega)) (pow_nonneg ha0 8) hl8 hh8
    rw [hneg2_even 4] at hmul
    have hadd := InIv_add (by simpa using hLtail 7 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 9 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 5 (by omega)) (pow_nonneg ha0 9) hl9 hh9
    rw [hneg2_odd 4] at hmul
    have hadd := InIv_add (by simpa using hLtail 8 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 10 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 4 (by omega)) (pow_nonneg ha0 10) hl10 hh10
    rw [hneg2_even 5] at hmul
    have hadd := InIv_add (by simpa using hLtail 9 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 11 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 3 (by omega)) (pow_nonneg ha0 11) hl11 hh11
    rw [hneg2_odd 5] at hmul
    have hadd := InIv_add (by simpa using hLtail 10 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 12 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 2 (by omega)) (pow_nonneg ha0 12) hl12 hh12
    rw [hneg2_even 6] at hmul
    have hadd := InIv_add (by simpa using hLtail 11 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 13 =>
    have hmul := ivMulSignedNat2_spec (neg := negB) (hstep 1 (by omega)) (pow_nonneg ha0 13) hl13 hh13
    rw [hneg2_odd 6] at hmul
    have hadd := InIv_add (by simpa using hLtail 12 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hdiv_norm pL0, hdiv_norm pR0, hmod_norm, List.getD_cons_zero, List.getD_cons_succ] using hadd
  | 14 =>
    have hmul := ivMulSignedNat2_spec (neg := true) (hstep 0 (by omega)) (pow_nonneg ha0 14) hl14 hh14
    rw [hneg2_even 7] at hmul
    have hadd := InIv_add (by simpa using hLtail 13 (by omega)) hmul
    simpa only [m2lDens, m2lPBNat, hmod_norm, List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one] using hadd
  | 0 => omega
  | n + 15 => omega

private lemma panel_tail_bound {wBN rhoHi rp : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) (hrp : ρ ^ 15 ≤ (rp : ℝ) / (S : ℝ)) :
    let wr := Nat.div (Nat.add (Nat.mul wBN rp) Sm1) S
    let tDen := Nat.mul 15 (Nat.sub S rhoHi)
    let tail := Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen
    (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) := by
  intro wr tDen tail
  have hwr : ((wBN : ℝ) / S) * ρ ^ 15 ≤ (wr : ℝ) / S :=
    nat_pow_mul_hi (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) (pow_nonneg hρ0 15) le_rfl hrp
  have h1mPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have htDenPos : 0 < tDen := Nat.mul_pos (by omega) h1mPos
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDenPos
  have h1mCast : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoLt.le]
  have h1mLe : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by
    have := (le_div_iff₀ Sr_pos).mp hρHi; linarith
  have h1mRPos : (0 : ℝ) < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1mCast]; exact_mod_cast h1mPos
  have htDenLe : (tDen : ℝ) ≤ (15 : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change ((15 * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, h1mCast]
    exact mul_le_mul_of_nonneg_left h1mLe (by positivity)
  have hceil : ((wr * S : ℕ) : ℝ) ≤ (tail : ℝ) * (tDen : ℝ) := by
    exact_mod_cast (show wr * S ≤ tail * tDen by
      change wr * S ≤ ((wr * S + (tDen - 1)) / tDen) * tDen
      have hdm := Nat.div_add_mod (wr * S + (tDen - 1)) tDen
      have hlt := Nat.mod_lt (wr * S + (tDen - 1)) htDenPos
      rw [Nat.mul_comm] at hdm; omega)
  have h1mρPos : 0 < 1 - ρ := by
    have : (0 : ℝ) < (S : ℝ) * (1 - ρ) := lt_of_lt_of_le h1mRPos h1mLe; nlinarith [Sr_pos]
  have hStep1 : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤
      ((wr : ℝ) * (S : ℝ)) / (tDen : ℝ) := by
    have hlhs : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) =
        (((wBN : ℝ) / S) * ρ ^ 15 * (S : ℝ)) * (S : ℝ) / ((15 : ℝ) * ((S : ℝ) * (1 - ρ))) := by
      push_cast; field_simp [Sr_pos.ne', h1mρPos.ne']
    rw [hlhs]
    have hnum : ((wBN : ℝ) / S) * ρ ^ 15 * (S : ℝ) ≤ (wr : ℝ) := (le_div_iff₀ Sr_pos).mp hwr
    exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg wr) Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum Sr_pos.le) htDenR htDenLe
  exact hStep1.trans ((div_le_iff₀ htDenR).mpr (by push_cast at hceil; linarith))

private lemma tuple8_fst_zero6 {α β γ δ ε ζ η : Type} {t : ℕ × α × β × γ × δ × ε × ζ × η} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3, a4, a5, a6, a7⟩; dsimp only at h ⊢; subst h; rfl

private lemma intSignAbs_sub_eq6 (a b : Int) :
    intSignAbs (Int.sub a b) = (decide (a < b), (a - b).natAbs) := by
  unfold intSignAbs
  cases h : Int.sub a b with
  | ofNat v =>
    have hZ : a - b = (v : ℤ) := h
    have hnot : ¬(a < b) := by omega
    simp [hnot, hZ]
  | negSucc v =>
    have hZ : a - b = Int.negSucc v := h
    have hlt : a < b := by omega
    simp [hlt, hZ]

private lemma nat_pow_step_hi6 {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (S : ℝ)) (hy : y ≤ (b : ℝ) / (S : ℝ)) :
    x * y ≤ ((Nat.div (Nat.add (Nat.mul a b) Sm1) S : ℕ) : ℝ) / (S : ℝ) :=
  nat_pow_mul_hi hx0 hy0 hx hy

private lemma panelTail15Nat_bound {wBN rhoHi : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) :
    (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤
      (panelTail15Nat wBN rhoHi : ℝ) := by
  delta panelTail15Nat
  rw [Nat.ble_eq.mpr hrhoLt.le]; dsimp only
  let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
  let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
  let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
  let rp12 := Nat.div (Nat.add (Nat.mul rp6 rp6) Sm1) S
  let rp := Nat.div (Nat.add (Nat.mul rp12 rp3) Sm1) S
  have hrp2 : ρ ^ 2 ≤ (rp2 : ℝ) / S := by rw [pow_two]; exact nat_pow_step_hi6 hρ0 hρ0 hρHi hρHi
  have hrp3 : ρ ^ 3 ≤ (rp3 : ℝ) / S := by rw [pow_succ]; exact nat_pow_step_hi6 (pow_nonneg hρ0 2) hρ0 hrp2 hρHi
  have hrp6 : ρ ^ 6 ≤ (rp6 : ℝ) / S := by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact nat_pow_step_hi6 (pow_nonneg hρ0 3) (pow_nonneg hρ0 3) hrp3 hrp3
  have hrp12 : ρ ^ 12 ≤ (rp12 : ℝ) / S := by rw [show (12 : ℕ) = 6 + 6 from rfl, pow_add]; exact nat_pow_step_hi6 (pow_nonneg hρ0 6) (pow_nonneg hρ0 6) hrp6 hrp6
  have hrp15 : ρ ^ 15 ≤ (rp : ℝ) / S := by rw [show (15 : ℕ) = 12 + 3 from rfl, pow_add]; exact nat_pow_step_hi6 (pow_nonneg hρ0 12) (pow_nonneg hρ0 3) hrp12 hrp3
  exact panel_tail_bound (wBN := wBN) hρ0 hρHi hrhoLt hrp15

private lemma addM2LToLocalCoreNat_unpack {ad wBN rhoHi aLo aHi bLo bHi : Nat} {negB : Bool} {l0 : Iv} {lTail MB res : List Iv}
    (hok : addM2LToLocalCoreNat ad wBN rhoHi aLo aHi bLo bHi negB l0 lTail MB = some res) :
    ∃ pv prv cLP cLN cHP cHN sAs,
      rhoHi < S ∧
      pack14PanelM2L bLo bHi negB MB = (0, pv, prv, cLP, cLN, cHP, cHN, sAs) ∧
      let c0Init := ivMul (logDiv ad S) (MB.headD ivZero)
      let tail := panelTail15Nat wBN rhoHi
      let c0Lo := Int.add c0Init.1 (Int.sub (Int.ofNat (Nat.add cLP 820846327776040012411901369543860969786994236)) (Int.ofNat (Nat.add (Nat.add cLN 63216814932087208007449304202898163701306914) tail)))
      let c0Hi := Int.add c0Init.2 (Int.sub (Int.ofNat (Nat.add (Nat.add cHP 820846327776040012411901369543860969786994236) tail)) (Int.ofNat (Nat.add cHN 63216814932087208007449304202898163701306914)))
      let r0 := (Int.add l0.1 (Int.mul c0Hi (-2)), Int.add l0.2 (Int.mul c0Lo (-2)))
      unpack14PanelAdd aLo aHi negB (Nat.mul pv m2lPacked) (Nat.mul prv m2lAbsPacked) sAs r0 lTail = some res := by
  delta addM2LToLocalCoreNat addM2LToLocalCoreNatTail at hok
  generalize hpk : pack14PanelM2L bLo bHi negB MB = pk at hok
  rcases pk with ⟨bad, pv, prv, cLP, cLN, cHP, cHN, sAs⟩
  dsimp only at hok
  cases hrhoBle : Nat.ble rhoHi Sm1 with
  | false => rw [hrhoBle] at hok; cases hok
  | true =>
    cases hgate : Nat.beq bad 0 with
    | false => rw [hrhoBle, hgate] at hok; cases hok
    | true =>
      rw [hrhoBle, hgate] at hok; dsimp only at hok
      have hbad : bad = 0 := Nat.beq_eq.mp hgate
      subst hbad
      have hSm1Lt : Sm1 < S := by decide
      have hrhoLt : rhoHi < S := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hrhoBle) hSm1Lt
      exact ⟨pv, prv, cLP, cLN, cHP, cHN, sAs, hrhoLt, rfl, hok⟩

theorem addM2LToLocalNatOpt_spec {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {L res : LocalPoly} {mP hP : Int} {B : NodeData} {f : ℝ → ℝ}
    (hD : DataValid N e G getKnot getHeight getSlope) (hL : LocalPolyEncl f ((mP : ℝ) / S) ((hP : ℝ) / S) L)
    (hhP : 0 < hP) (hB : NodeValid N e G B)
    (hAdBnd : (mP - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : addM2LToLocalNatOpt L mP hP B = some res) :
    LocalPolyEncl (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hP : ℝ) / S) res := by
  obtain ⟨hLlen, hLpt⟩ := hL
  have ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, hBw0⟩ := hB
  cases hLc : L with
  | nil => simp [hLc] at hLlen
  | cons l0 lTail =>
    have hLtLen : lTail.length = 14 := by rw [hLc] at hLlen; simp only [List.length_cons, P_ORD] at hLlen; omega
    cases hhPc : hP with | negSucc _ => rw [hhPc] at hhP; omega | ofNat hPN =>
    cases hhBc : B.2.2.2.1 with | negSucc _ => rw [hhBc] at hBhPos; omega | ofNat hBN =>
    cases hwBc : B.2.2.2.2.1 with | negSucc _ => rw [hwBc] at hBw0; omega | ofNat wBN =>
    have hhPN : 0 < hPN := Int.ofNat_lt.mp (by rwa [hhPc] at hhP)
    have hhBN : 0 < hBN := Int.ofNat_lt.mp (by rwa [hhBc] at hBhPos)
    delta addM2LToLocalNatOpt at hres
    rw [hLc, hhPc, hhBc, hwBc, intSignAbs_sub_eq6] at hres; dsimp only at hres
    let negA : Bool := decide (mP < B.2.2.1)
    let ad : ℕ := (mP - B.2.2.1).natAbs
    have had_eq : ad = (mP - B.2.2.1).natAbs := rfl
    cases had0 : Nat.beq ad 0 with
    | true =>
      have had0' : Nat.beq (mP - B.2.2.1).natAbs 0 = true := had0
      rw [had0'] at hres; cases hres
    | false =>
      have had0' : Nat.beq (mP - B.2.2.1).natAbs 0 = false := had0
      rw [had0'] at hres; dsimp only at hres
      have hadPos : 0 < ad := by cases h : ad with | zero => rw [h] at had0; cases had0 | succ _ => exact Nat.succ_pos _
      obtain ⟨pv, prv, cLP, cLN, cHP, cHN, sAs, hrhoLt, hpkEq, hunp⟩ := addM2LToLocalCoreNat_unpack hres
      let negB : Bool := !negA
      let m : ℝ := (mP : ℝ) / S; let h : ℝ := (hPN : ℝ) / S
      let mB : ℝ := (B.2.2.1 : ℝ) / S; let hB_r : ℝ := (hBN : ℝ) / S
      let d : ℝ := m - mB; let α : ℝ := h / d; let β : ℝ := -hB_r / d; let ρ : ℝ := (h + hB_r) / |d|
      have hd_eq : d = ((mP - B.2.2.1 : Int) : ℝ) / S := by dsimp [d, m, mB]; push_cast; ring
      have hd_abs : |d| = (ad : ℝ) / S := by
        rw [hd_eq, abs_div, abs_of_pos Sr_pos, had_eq, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      have hα_sign : (if negB then ((hPN : ℝ) / (ad : ℝ)) else -((hPN : ℝ) / (ad : ℝ))) = α := by
        by_cases hlt : mP < B.2.2.1
        · have hnegBF : negB = false := by simp [negB, negA, hlt]
          have hR : ((mP - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
            have hZ : mP - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
            rw [hZ]; push_cast; rfl
          simp only [hnegBF, Bool.false_eq_true, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
        · have hnegBT : negB = true := by simp [negB, negA, hlt]
          have hR : ((mP - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
            have hZ : mP - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
            exact_mod_cast hZ
          simp only [hnegBT, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
      have hβ_sign : (if negB then -((hBN : ℝ) / (ad : ℝ)) else (hBN : ℝ) / (ad : ℝ)) = β := by
        by_cases hlt : mP < B.2.2.1
        · have hnegBF : negB = false := by simp [negB, negA, hlt]
          have hR : ((mP - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
            have hZ : mP - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
            rw [hZ]; push_cast; rfl
          simp only [hnegBF, Bool.false_eq_true, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
        · have hnegBT : negB = true := by simp [negB, negA, hlt]
          have hR : ((mP - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
            have hZ : mP - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
            exact_mod_cast hZ
          simp only [hnegBT, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hPN hBN) S) (Nat.sub ad 1)) ad
      have hρ_eq : ρ = ((Nat.add hPN hBN : ℕ) : ℝ) / (ad : ℝ) := by
        dsimp [ρ, h, hB_r]; rw [hd_abs]; push_cast; field_simp [Sr_pos.ne']
      have hρ0 : 0 ≤ ρ := by rw [hρ_eq]; positivity
      have hρHi : ρ ≤ (rhoHi : ℝ) / S := by rw [hρ_eq]; exact (nat_div_scale_bounds hadPos).2
      have hsepNat : (hP + B.2.2.2.1).natAbs < (mP - B.2.2.1).natAbs := by
        have hρ1 : ρ < 1 := lt_of_le_of_lt hρHi ((div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt))
        rw [hρ_eq, div_lt_one (by exact_mod_cast hadPos)] at hρ1
        have hlt : hPN + hBN < ad := by exact_mod_cast hρ1
        rw [hhPc, hhBc, ← had_eq]
        change ((hPN + hBN : ℕ) : ℤ).natAbs < ad
        simpa only [Int.natAbs_natCast] using hlt
      obtain ⟨haLo, haHi⟩ := nat_div_scale_bounds (hN := hPN) hadPos
      obtain ⟨hbLo, hbHi⟩ := nat_div_scale_bounds (hN := hBN) hadPos
      have hP14 : P_ORD = 14 := rfl
      obtain ⟨mA_, rA_, hmA, hrA, hpv, hprv, hsALen, hsA, hA_, hc0Lo, hc0Hi⟩ :=
        pack14PanelM2L_spec hBMlen (fun r hr => by simpa [hhBc] using hBM r (by omega)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbLo hbHi hpkEq
      have hS128 : S ≤ 2 ^ 128 := by decide
      have hlogd : InIv (Real.log |d|) (logDiv ad S) := by
        rw [hd_abs]; exact InIv_logRat hadPos S_pos (by rw [had_eq]; exact hAdBnd) (hS128.trans (Nat.le_mul_of_pos_left _ hadPos))
      have hm0B : InIv (blockNormMoment e G B.1 B.2.1 mB hB_r 0) (B.2.2.2.2.2.headD ivZero) := by
        have h0 := hBM 0 (Nat.zero_le _); rw [hhBc] at h0
        cases hc : B.2.2.2.2.2 with
        | nil => rw [hc] at hBMlen; simp [P_ORD] at hBMlen
        | cons x xs => simpa [hc] using h0
      let c0Init := ivMul (logDiv ad S) (B.2.2.2.2.2.headD ivZero)
      have hc0Init : InIv (Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0) c0Init := InIv_mul hlogd hm0B
      let tail := panelTail15Nat wBN rhoHi
      have htail : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) :=
        panelTail15Nat_bound hρ0 hρHi hrhoLt
      let c0Lo := Int.add c0Init.1 (Int.sub (Int.ofNat (Nat.add cLP 820846327776040012411901369543860969786994236)) (Int.ofNat (Nat.add (Nat.add cLN 63216814932087208007449304202898163701306914) tail)))
      let c0Hi := Int.add c0Init.2 (Int.sub (Int.ofNat (Nat.add (Nat.add cHP 820846327776040012411901369543860969786994236) tail)) (Int.ofNat (Nat.add cHN 63216814932087208007449304202898163701306914)))
      let r0 : Iv := (Int.add l0.1 (Int.mul c0Hi (-2)), Int.add l0.2 (Int.mul c0Lo (-2)))
      have hres_len : res.length = 15 := by
        obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13, hsE⟩ := list_eq_14 hsALen
        obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14, htE⟩ := list_eq_14 hLtLen
        have htmp := hunp
        rw [hsE, htE] at htmp; delta unpack14PanelAdd at htmp; dsimp only at htmp
        rw [← Option.some.inj htmp]; rfl
      refine ⟨hres_len, fun u hu => ?_⟩
      obtain ⟨cL, hcL_iv, hcL_eq⟩ := hLpt u hu
      have hAn := addM2LToLocal_analytic_err hD hhP hB hsepNat hu
      dsimp only at hAn
      rw [hhPc, hhBc, hwBc] at hAn
      let c0Exact : ℝ := Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0 +
        ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1))
      let cjExact : ℕ → ℝ := fun j =>
        if j = 0 then c0Exact
        else α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - j))
      let errU : ℝ := (∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
        ∑ j ∈ Finset.range 15, cjExact j * u ^ j
      have herrS : |(S : ℝ) * errU| ≤ (tail : ℝ) := by
        rw [abs_mul, abs_of_pos Sr_pos]
        exact (mul_le_mul_of_nonneg_left hAn Sr_pos.le).trans htail
      have habsE := abs_le.mp herrS
      have hr0_iv : InIv (cL 0 + (-2 : ℝ) * (c0Exact + errU)) r0 := by
        have hcL0 : InIv (cL 0) l0 := by simpa [hLc] using hcL_iv 0 (by omega)
        rcases hcL0 with ⟨hL0l, hL0h⟩; rcases hc0Init with ⟨hiL, hiH⟩
        rw [hβ_sign] at hc0Lo hc0Hi
        have hia : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
        have his : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
        have him : ∀ x y : ℤ, Int.mul x y = x * y := fun _ _ => rfl
        have hS_c0 : (S : ℝ) * (cL 0 + (-2 : ℝ) * (c0Exact + errU)) =
            (S : ℝ) * cL 0 + (-2 : ℝ) * ((S : ℝ) * (Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0) +
              (S : ℝ) * (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1))) +
              (S : ℝ) * errU) := by dsimp [c0Exact]; ring
        dsimp only [r0, c0Lo, c0Hi]
        dsimp only [mB, hB_r] at hS_c0 hiL hiH
        simp only [InIv, hia, his, him, nat_add_eq, Int.ofNat_eq_natCast] at hiL hiH hc0Lo hc0Hi habsE ⊢
        push_cast
        rw [hS_c0]
        constructor <;> linarith
      have hres'' := hunp
      rw [hpv, hprv] at hres''
      obtain ⟨_, h0ok, hjok⟩ := unpack14PanelAdd_spec hmA hrA hsALen hLtLen
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) haLo haHi hsA
        (fun t ht => by have h := hA_ t ht; rw [hβ_sign] at h; exact h)
        hr0_iv (fun i hi => by simpa [hLc] using hcL_iv (i + 1) (by omega)) hres''
      refine ⟨fun j => if j = 0 then cL 0 + (-2 : ℝ) * (c0Exact + errU) else cL j + (-2 : ℝ) * cjExact j, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa using h0ok
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, cjExact]
          have h1 := hjok (j' + 1) (by omega) (by omega)
          rw [hα_sign] at h1; exact h1
      · have hsum_split : ∑ j ∈ Finset.range 15, (if j = 0 then cL 0 + (-2 : ℝ) * (c0Exact + errU) else cL j + (-2 : ℝ) * cjExact j) * u ^ j =
            (∑ j ∈ Finset.range 15, cL j * u ^ j) + (-2 : ℝ) * (c0Exact + errU + ∑ x ∈ Finset.range 14, cjExact (x + 1) * u ^ (x + 1)) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun j => cL j * u ^ j)]
          simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one, add_mul, Finset.sum_add_distrib]
          have : ∑ x ∈ Finset.range 14, (-2 : ℝ) * cjExact (x + 1) * u ^ (x + 1) =
              (-2 : ℝ) * ∑ x ∈ Finset.range 14, cjExact (x + 1) * u ^ (x + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this]; ring
        have hsplit_e : c0Exact + errU + ∑ x ∈ Finset.range 14, cjExact (x + 1) * u ^ (x + 1) =
            ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y := by
          dsimp [errU]; rw [Finset.sum_range_succ']; simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one, cjExact]; ring
        rw [hhPc] at hcL_eq
        dsimp only [P_ORD, m, h] at hcL_eq hsplit_e ⊢
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hcL_eq ⊢
        rw [hsum_split, hsplit_e, hcL_eq]

end Trace86.Fmm

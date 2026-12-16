module

public import Trace86.FmmNatFastSound2
import Trace86.FmmPolyNatFastSound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_add_eq_zero_iff3 {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma nat_div_pow_iter (x B k : ℕ) : Nat.div (x / B ^ k) B = x / B ^ (k + 1) := by
  change (x / B ^ k) / B = x / B ^ (k + 1)
  rw [Nat.div_div_eq_div_mul, pow_succ]

private lemma binomDens14_pos_k :
    (List.range 15).all (fun k => decide (0 < binomDens14.getD k 0)) = true := by decide

theorem unpack15BinomIv_spec {mA rA aA mB rB hBL sAs sBs : List ℕ} {res : List Iv} {fa fb : ℕ → ℝ}
    (hmA : mA.length = 15) (hrA : rA.length = 15) (haA : aA.length = 15)
    (hmB : mB.length = 15) (hrB : rB.length = 15) (hhB : hBL.length = 15)
    (hsALen : sAs.length = 15) (hsBLen : sBs.length = 15)
    (hsA : ∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0)
    (hsB : ∀ k < 15, sBs.getD k 0 = ∑ j ∈ Finset.range (k + 1), mB.getD j 0)
    (hA : ∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
      ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
      |(S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i) - (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ))
    (hB : ∀ j < 15, mB.getD j 0 ≤ 2 * M_BIN ∧ rB.getD j 0 ≤ M_BIN ∧
      hBL.getD j 0 = ((mB.getD j 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD j 0 ∧ hBL.getD j 0 ≤ 2 * M_BIN ∧
      |(S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j) - (((mB.getD j 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rB.getD j 0 : ℝ))
    (hres : unpack15BinomIv (Nat.mul (packBase B_BIN mA) (packBase B_BIN mB))
              (Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL))
              (Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)) sAs sBs = some res) :
    res.length = 15 ∧
    ∀ k < 15, InIv (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)))
      (res.getD k ivZero) := by
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14, rfl⟩ := list_eq_15 hsALen
  obtain ⟨sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14, rfl⟩ := list_eq_15 hsBLen
  delta unpack15BinomIv at hres; dsimp only at hres
  have hresEq := Option.some.inj hres
  rw [← hresEq]
  have hstep : ∀ (k : ℕ) (hk : k < 15),
      InIv (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)))
        (natUnbiasIv M_BIN M_BIN MM_BIN (k + 1) (binomDens14.getD k 0)
          ((Nat.mul (packBase B_BIN mA) (packBase B_BIN mB) / B_BIN ^ k) % B_BIN)
          ([sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14].getD k 0)
          ([sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14].getD k 0)
          (Nat.add ((Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL) / B_BIN ^ k) % B_BIN)
                   ((Nat.mul (packBase B_BIN aA) (packBase B_BIN rB) / B_BIN ^ k) % B_BIN))) := by
    intro k hk
    have hdPos : 0 < binomDens14.getD k 0 := by
      have := List.all_eq_true.mp binomDens14_pos_k k (List.mem_range.mpr hk)
      simpa using this
    rw [hsA k hk, hsB k hk]
    exact natUnbiasIv_spec hdPos (binom_conv_abs_err le_rfl hk hmA hrA haA hmB hrB hhB hA hB)
  refine ⟨rfl, fun k hk => ?_⟩
  match k with
  | 0 => simpa [binomDens14, nat_div_eq, nat_mod_eq] using hstep 0 (by omega)
  | 1 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 1 (by omega)
  | 2 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 2 (by omega)
  | 3 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 3 (by omega)
  | 4 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 4 (by omega)
  | 5 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 5 (by omega)
  | 6 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 6 (by omega)
  | 7 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 7 (by omega)
  | 8 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 8 (by omega)
  | 9 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 9 (by omega)
  | 10 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 10 (by omega)
  | 11 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 11 (by omega)
  | 12 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 12 (by omega)
  | 13 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 13 (by omega)
  | 14 => simpa [binomDens14, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hstep 14 (by omega)
  | n + 15 => omega

theorem energy_term_shift_spec {k d0 d Q qkd kMM l sA sB rad : ℕ} {T : ℝ}
    (hk : 0 < k) (hd0 : 0 < d0) (hd : d = k * d0) (hqkd : qkd = Q * d)
    (habs : |T * (S : ℝ) * (d0 : ℝ) -
      (((l : ℤ) + (kMM : ℤ) - (M_BIN : ℤ) * (sA : ℤ) - (M_BIN : ℤ) * (sB : ℤ) : ℤ) : ℝ)| ≤ (rad : ℝ))
    (hge : Nat.sub (Nat.add (Nat.mul M_BIN (Nat.add sA sB)) rad) (Nat.add (Nat.add l kMM) qkd) = 0) :
    let pos := Nat.add (Nat.add l kMM) qkd
    let neg := Nat.mul M_BIN (Nat.add sA sB)
    let negR := Nat.add neg rad
    (((Nat.div (Nat.sub pos negR) d : ℕ) : ℝ) - (Q : ℝ)) ≤ (S : ℝ) * (T / (k : ℝ)) ∧
    (S : ℝ) * (T / (k : ℝ)) ≤ (((Nat.div (Nat.add (Nat.sub (Nat.add pos rad) neg) (d - 1)) d : ℕ) : ℝ) - (Q : ℝ)) := by
  intro pos neg negR
  have hdPos : 0 < d := by rw [hd]; exact Nat.mul_pos hk hd0
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdPos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd0R : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
  have hge' : negR ≤ (l + kMM) + Q * d := by
    change negR - ((l + kMM) + qkd) = 0 at hge; rw [hqkd] at hge; omega
  have hge2 : neg ≤ (l + kMM + rad) + Q * d := by
    have : neg ≤ negR := Nat.le_add_right _ _; omega
  have hloS := nat_div_lo_shift (pos := l + kMM) (negR := negR) (d := d) (Q := Q) hdPos hge'
  have hhiS := nat_div_hi_shift (posR := l + kMM + rad) (neg := neg) (d := d) (Q := Q) hdPos hge2
  have hmid_lo : ((((l + kMM : ℕ) : ℤ) - (negR : ℤ) : ℤ) : ℝ) / (d : ℝ) ≤ (S : ℝ) * (T / (k : ℝ)) := by
    rw [div_le_iff₀ hdR]
    have h1 := (abs_le.mp habs).1
    have hd_cast : (d : ℝ) = (k : ℝ) * (d0 : ℝ) := by rw [hd]; push_cast; rfl
    have hrew : (S : ℝ) * (T / (k : ℝ)) * (d : ℝ) = T * (S : ℝ) * (d0 : ℝ) := by
      rw [hd_cast]; field_simp [hkR.ne']
    have hnegR : (negR : ℝ) = (M_BIN : ℝ) * ((sA : ℝ) + (sB : ℝ)) + (rad : ℝ) := by
      change ((M_BIN * (sA + sB) + rad : ℕ) : ℝ) = _; push_cast; rfl
    rw [hrew]; push_cast at h1 ⊢; linarith
  have hmid_hi : (S : ℝ) * (T / (k : ℝ)) ≤ ((((l + kMM + rad : ℕ) : ℤ) - (neg : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    have h2 := (abs_le.mp habs).2
    have hd_cast : (d : ℝ) = (k : ℝ) * (d0 : ℝ) := by rw [hd]; push_cast; rfl
    have hrew : (S : ℝ) * (T / (k : ℝ)) * (d : ℝ) = T * (S : ℝ) * (d0 : ℝ) := by
      rw [hd_cast]; field_simp [hkR.ne']
    have hneg : (neg : ℝ) = (M_BIN : ℝ) * ((sA : ℝ) + (sB : ℝ)) := by
      change ((M_BIN * (sA + sB) : ℕ) : ℝ) = _; push_cast; rfl
    rw [hrew]; push_cast at h2 ⊢; linarith
  constructor
  · exact le_trans (by change (((((l + kMM) + qkd - negR) / d : ℕ) : ℝ) - (Q : ℝ)) ≤ _; rw [hqkd]; exact hloS) hmid_lo
  · refine le_trans hmid_hi ?_
    have hsub_eq : (l + kMM) + qkd + rad - neg = (l + kMM + rad) + Q * d - neg := by rw [hqkd]; omega
    change _ ≤ (((((l + kMM) + qkd + rad - neg + (d - 1)) / d : ℕ) : ℝ) - (Q : ℝ))
    rw [hsub_eq]; exact hhiS

theorem nat_div_scale_bounds {hN ad : ℕ} (had : 0 < ad) :
    ((Nat.div (Nat.mul hN S) ad : ℕ) : ℝ) / (S : ℝ) ≤ (hN : ℝ) / (ad : ℝ) ∧
    (hN : ℝ) / (ad : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul hN S) (Nat.sub ad 1)) ad : ℕ) : ℝ) / (S : ℝ) := by
  have hadR : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  constructor
  · rw [div_le_iff₀ Sr_pos]
    calc ((Nat.div (Nat.mul hN S) ad : ℕ) : ℝ) ≤ ((hN * S : ℕ) : ℝ) / (ad : ℝ) := Nat.cast_div_le
      _ = (hN : ℝ) / (ad : ℝ) * (S : ℝ) := by push_cast; ring
  · rw [le_div_iff₀ Sr_pos]
    have hceil : ((hN * S : ℕ) : ℝ) ≤ (((hN * S + (ad - 1)) / ad : ℕ) : ℝ) * (ad : ℝ) := by
      exact_mod_cast (show hN * S ≤ ((hN * S + (ad - 1)) / ad) * ad by
        have hdm := Nat.div_add_mod (hN * S + (ad - 1)) ad
        have hlt := Nat.mod_lt (hN * S + (ad - 1)) had
        rw [Nat.mul_comm] at hdm; omega)
    rw [show (hN : ℝ) / (ad : ℝ) * (S : ℝ) = ((hN * S : ℕ) : ℝ) / (ad : ℝ) by push_cast; ring, div_le_iff₀ hadR]
    exact hceil

private lemma tuple5_fst_zero {α β γ δ : Type} {t : ℕ × α × β × γ × δ} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3, a4⟩; dsimp only at h ⊢; subst h; rfl

private lemma tuple6_fst_zero {α β γ δ ε : Type} {t : ℕ × α × β × γ × δ × ε} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3, a4, a5⟩; dsimp only at h ⊢; subst h; rfl

private theorem m2m_part2 {mP mC : Int} {hPN hCN : ℕ} {res : List Iv} {fc : ℕ → ℝ}
    {negD : Bool} {dmN : ℕ} {mA rA aA mB rB hBL sAs sBs : List ℕ}
    (hdelEq : (if negD then -((dmN : ℝ) / (hPN : ℝ)) else (dmN : ℝ) / (hPN : ℝ)) =
      ((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S))
    (hmA : mA.length = 15) (hrA : rA.length = 15) (haA : aA.length = 15)
    (hmB : mB.length = 15) (hrB : rB.length = 15) (hhB : hBL.length = 15)
    (hsAL : sAs.length = 15) (hsBL : sBs.length = 15)
    (hsA : ∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0)
    (hsB : ∀ k < 15, sBs.getD k 0 = ∑ j ∈ Finset.range (k + 1), mB.getD j 0)
    (hA : ∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
      ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
      |(S : ℝ) * ((f14List.getD i 0 : ℝ) * (if negD then -((dmN : ℝ) / (hPN : ℝ)) else (dmN : ℝ) / (hPN : ℝ)) ^ i) -
        (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ))
    (hB : ∀ j < 15, mB.getD j 0 ≤ 2 * M_BIN ∧ rB.getD j 0 ≤ M_BIN ∧
      hBL.getD j 0 = ((mB.getD j 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD j 0 ∧ hBL.getD j 0 ≤ 2 * M_BIN ∧
      |(S : ℝ) * ((f14List.getD j 0 : ℝ) * (((hCN : ℝ) / (hPN : ℝ)) ^ j * fc j)) -
        (((mB.getD j 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rB.getD j 0 : ℝ))
    (hok : unpack15BinomIv (Nat.mul (packBase B_BIN mA) (packBase B_BIN mB))
              (Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL))
              (Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)) sAs sBs = some res) :
    res.length = 15 ∧
    ∀ r < 15, InIv (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
        ((((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S)) ^ (r - j) *
         ((((hCN : ℝ) / S) / ((hPN : ℝ) / S)) ^ j * fc j)))
      (res.getD r ivZero) := by
  obtain ⟨hrLen, hrGet⟩ := unpack15BinomIv_spec hmA hrA haA hmB hrB hhB hsAL hsBL hsA hsB hA hB hok
  refine ⟨hrLen, fun r hr => ?_⟩
  have h1 := hrGet r hr
  have hsigEq : ((hCN : ℝ) / (S : ℝ)) / ((hPN : ℝ) / (S : ℝ)) = (hCN : ℝ) / (hPN : ℝ) := by
    field_simp [Sr_pos.ne']
  rw [hdelEq] at h1
  rw [hsigEq]
  convert h1 using 1
  refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j1 h1' j2 h2' heq; rw [Finset.mem_range] at h1' h2'; omega
  · intro i hi; rw [Finset.mem_range] at hi; exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.choose_symm hjr, show r - (r - j) = j by omega]

private theorem m2m_after_packs {mP mC : Int} {hPN hCN : ℕ} {cM res : List Iv} {fc : ℕ → ℝ}
    (hhPN : 0 < hPN) (hcLen : cM.length = 15)
    (hfc : ∀ r < 15, InIv (fc r) (cM.getD r ivZero))
    (negD : Bool) (dmN : ℕ)
    {pa pra pma : ℕ} {sAs : List ℕ} {pb prb pmb phb : ℕ} {sBs : List ℕ}
    (hdelEq : (if negD then -((dmN : ℝ) / (hPN : ℝ)) else (dmN : ℝ) / (hPN : ℝ)) =
      ((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S))
    (hpA : pack15PurePowBin (Nat.div (Nat.mul dmN S) hPN) (Nat.div (Nat.add (Nat.mul dmN S) (Nat.sub hPN 1)) hPN) negD = (0, pa, pra, pma, sAs))
    (hpB : pack15IvPowBin (Nat.div (Nat.mul hCN S) hPN) (Nat.div (Nat.add (Nat.mul hCN S) (Nat.sub hPN 1)) hPN) false cM = (0, pb, prb, pmb, phb, sBs))
    (hok : unpack15BinomIv (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs = some res) :
    res.length = 15 ∧
    ∀ r < 15, InIv (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
        ((((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S)) ^ (r - j) *
         ((((hCN : ℝ) / S) / ((hPN : ℝ) / S)) ^ j * fc j)))
      (res.getD r ivZero) := by
  obtain ⟨hdLo, hdHi⟩ := nat_div_scale_bounds (hN := dmN) hhPN
  obtain ⟨hsLo, hsHi⟩ := nat_div_scale_bounds (hN := hCN) hhPN
  obtain ⟨mA, rA, aA, hmA, hrA, haA, hpa, hpra, hpma, hsAL, hsA, hA⟩ :=
    pack15PurePowBin_spec (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hdLo hdHi hpA
  obtain ⟨mB, rB, aB, hB_, hmB, hrB, _, hhB, hpb, hprb, _, hphb, hsBL, hsB, hB⟩ :=
    pack15IvPowBin_spec hcLen hfc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsLo hsHi hpB
  rw [hpa, hpb, hpra, hphb, hpma, hprb] at hok
  exact m2m_part2 hdelEq hmA hrA haA hmB hrB hhB hsAL hsBL hsA hsB hA
    (fun j hj => by
      obtain ⟨c1, c2, c3, _, c5, c6, c7⟩ := hB j hj
      simp only [Bool.false_eq_true, ↓reduceIte] at c7
      exact ⟨c1, c2, by rw [c5, c3], c6, c7⟩) hok

private theorem m2mCoreNat_unpack {dLo dHi sLo sHi : ℕ} {negD : Bool} {cM res : List Iv}
    (hok : m2mCoreNat dLo dHi sLo sHi negD cM = some res) :
    ∃ (pa pra pma : ℕ) (sAs : List ℕ) (pb prb pmb phb : ℕ) (sBs : List ℕ),
      pack15PurePowBin dLo dHi negD = (0, pa, pra, pma, sAs) ∧
      pack15IvPowBin sLo sHi false cM = (0, pb, prb, pmb, phb, sBs) ∧
      unpack15BinomIv (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs = some res := by
  delta m2mCoreNat at hok
  rcases hpA : pack15PurePowBin dLo dHi negD with ⟨bA, pa, pra, pma, sAs⟩
  rcases hpB : pack15IvPowBin sLo sHi false cM with ⟨bB, pb, prb, pmb, phb, sBs⟩
  rw [hpA, hpB] at hok
  dsimp (config := { zeta := false }) only at hok
  cases hbz : Nat.beq (Nat.add bA bB) 0 with
  | false => rw [hbz] at hok; simp at hok
  | true =>
    rw [hbz] at hok; dsimp only at hok
    have hbad0 : Nat.add bA bB = 0 := by simpa [Nat.beq_eq] using hbz
    have ⟨hbA, hbB⟩ := nat_add_eq_zero_iff3 hbad0
    subst hbA hbB
    exact ⟨pa, pra, pma, sAs, pb, prb, pmb, phb, sBs, rfl, rfl, hok⟩

theorem m2mChildContribNatOpt_spec {mP hP mC hC : Int} {cM res : List Iv} {fc : ℕ → ℝ}
    (hhP : 0 < hP) (hhC : 0 < hC) (hcLen : cM.length = 15)
    (hfc : ∀ r < 15, InIv (fc r) (cM.getD r ivZero))
    (hres : m2mChildContribNatOpt mP hP mC hC cM = some res) :
    res.length = 15 ∧
    ∀ r < 15, InIv (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
        ((((mC : ℝ) / S - (mP : ℝ) / S) / ((hP : ℝ) / S)) ^ (r - j) *
         ((((hC : ℝ) / S) / ((hP : ℝ) / S)) ^ j * fc j)))
      (res.getD r ivZero) := by
  cases hP with
  | negSucc _ => omega
  | ofNat hPN =>
    cases hC with
    | negSucc _ => omega
    | ofNat hCN =>
      have hhPN : 0 < hPN := Int.ofNat_lt.mp hhP
      delta m2mChildContribNatOpt at hres
      dsimp (config := { zeta := false }) only at hres
      have hne0 : Nat.beq hPN 0 = false := by cases hPN with | zero => omega | succ _ => rfl
      rw [hne0] at hres
      dsimp (config := { zeta := false }) only at hres
      cases hsub : Int.sub mC mP with
      | ofNat v =>
        rw [hsub] at hres; dsimp only at hres
        obtain ⟨pa, pra, pma, sAs, pb, prb, pmb, phb, sBs, hpA, hpB, hok⟩ := m2mCoreNat_unpack hres
        have hdel : ((v : ℝ) / (hPN : ℝ)) = ((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S) := by
          have hZ : mC - mP = (v : ℤ) := hsub
          have hR : (mC : ℝ) - (mP : ℝ) = (v : ℝ) := by exact_mod_cast hZ
          rw [← sub_div, hR]; field_simp [Sr_pos.ne']
        exact m2m_after_packs hhPN hcLen hfc false v (by simpa using hdel) hpA hpB hok
      | negSucc v =>
        rw [hsub] at hres; dsimp only at hres
        obtain ⟨pa, pra, pma, sAs, pb, prb, pmb, phb, sBs, hpA, hpB, hok⟩ := m2mCoreNat_unpack hres
        have hdel : -(((Nat.add v 1 : ℕ) : ℝ) / (hPN : ℝ)) = ((mC : ℝ) / S - (mP : ℝ) / S) / ((hPN : ℝ) / S) := by
          have hZ : mC - mP = Int.negSucc v := hsub
          have hR : (mC : ℝ) - (mP : ℝ) = -((Nat.add v 1 : ℕ) : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hZ; rw [Int.cast_sub, Int.cast_negSucc] at this
            change _ = -((v + 1 : ℕ) : ℝ); push_cast at this ⊢; linarith
          rw [← sub_div, hR]; field_simp [Sr_pos.ne']
        exact m2m_after_packs hhPN hcLen hfc true (Nat.add v 1) (by simpa using hdel) hpA hpB hok

end Trace86.Fmm

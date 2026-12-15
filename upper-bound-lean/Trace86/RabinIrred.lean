module

public import Mathlib
public import AuxCommon.Basic

@[expose] public section


open Polynomial

namespace Trace86


private lemma dvd_of_pow_sub_one_dvd {p m d : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (h : p ^ m - 1 ∣ p ^ d - 1) : m ∣ d := by
  have h1 : ∀ k, (p ^ m - 1) ∣ (p ^ (m * k) - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hge1 : 1 ≤ p ^ (m * k) := Nat.one_le_pow _ _ (by omega)
      have hge2 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (by omega)
      have hmul : p ^ (m * (k + 1)) - 1 = (p ^ (m * k) - 1) * p ^ m + (p ^ m - 1) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        zify [hge1, hge2, show 1 ≤ p ^ (m * k) * p ^ m from Nat.mul_pos hge1 hge2]
        ring
      rw [hmul]
      exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  set q := d / m
  set r := d % m
  have hdiv : d = m * q + r := (Nat.div_add_mod d m).symm
  have hr_lt : r < m := Nat.mod_lt d hm
  have hpr_lt : p ^ r < p ^ m := Nat.pow_lt_pow_right (by omega) hr_lt
  have hge_mq : 1 ≤ p ^ (m * q) := Nat.one_le_pow _ _ (by omega)
  have hge_r : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
  have hge_d : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
  have hdecomp : p ^ d - 1 = (p ^ (m * q) - 1) * p ^ r + (p ^ r - 1) := by
    rw [hdiv, pow_add]
    zify [hge_mq, hge_r, show 1 ≤ p ^ (m * q) * p ^ r from Nat.mul_pos hge_mq hge_r]
    ring
  have hdvd_rem : p ^ m - 1 ∣ p ^ r - 1 := by
    rw [hdecomp] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (h1 q) _)).mp h
  have hrem_zero : p ^ r - 1 = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_rem
    omega
  have hpr1 : p ^ r = 1 := by omega
  have hr0 : r = 0 := by
    by_contra hne
    have : 2 ≤ p ^ r := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
    omega
  exact Nat.dvd_of_mod_eq_zero hr0

private lemma pow_sub_one_dvd_pow_sub_one {p m n : ℕ} (h : m ∣ n) : p ^ m - 1 ∣ p ^ n - 1 := by
  rcases h with ⟨k, rfl⟩
  by_cases hp : p = 0
  · subst hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [zero_pow hm.ne', zero_pow (Nat.mul_pos hm hk).ne']
  · induction k with
    | zero => simp
    | succ k ih =>
      have hge1 : 1 ≤ p ^ (m * k) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
      have hge2 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
      have hmul : p ^ (m * (k + 1)) - 1 = (p ^ (m * k) - 1) * p ^ m + (p ^ m - 1) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        zify [hge1, hge2, show 1 ≤ p ^ (m * k) * p ^ m from Nat.mul_pos hge1 hge2]
        ring
      rw [hmul]
      exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl


private lemma aeval_pow_prime_pow {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (α : K) (k : ℕ) (g : (ZMod p)[X]) :
    (aeval α g) ^ (p ^ k) = aeval (α ^ (p ^ k)) g := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hstep : ∀ (β : K) (x : (ZMod p)[X]), (aeval β x) ^ p = aeval (β ^ p) x := by
    intro β x
    induction x using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, map_add, add_pow_char, hf, hg]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, mul_pow, ← pow_mul, mul_comm n p, pow_mul]
      congr 1
      rw [← map_pow, ZMod.pow_card]
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, hstep, ← pow_mul, ← pow_succ]

theorem irreducible_zmod_of_rabin {p : ℕ} [hp : Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : 0 < f.natDegree)
    (hdvd_full : f ∣ X ^ (p ^ f.natDegree) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ f.natDegree →
      IsCoprime (X ^ (p ^ (f.natDegree / q)) - X) f) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact Nat.lt_irrefl 0 hdeg
  by_contra hnot
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, h, hgh, hgnu, hhnu⟩ : ∃ g h : (ZMod p)[X], f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hnu, fun a b hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hno a b hab ha)⟩
  have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have h0' : g.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
    have hc : c ≠ 0 := fun hc0 => hg0 (by rw [hc0, map_zero])
    exact hgnu (Polynomial.isUnit_C.mpr hc.isUnit)
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    have h0' : h.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
    have hc : c ≠ 0 := fun hc0 => hh0 (by rw [hc0, map_zero])
    exact hhnu (Polynomial.isUnit_C.mpr hc.isUnit)
  have hsum_deg : f.natDegree = g.natDegree + h.natDegree := by
    rw [hgh, Polynomial.natDegree_mul hg0 hh0]
  obtain ⟨r, hrirr, hrg⟩ := WfDvdMonoid.exists_irreducible_factor hgnu hg0
  have hrf : r ∣ f := hrg.trans ⟨h, hgh⟩
  have hr_pos : 0 < r.natDegree := by
    by_contra h0
    have h0' : r.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
    have hc : c ≠ 0 := fun hc0 => hrirr.ne_zero (by rw [hc0, map_zero])
    exact hrirr.not_isUnit (Polynomial.isUnit_C.mpr hc.isUnit)
  have hr_le_g : r.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hrg hg0
  have hr_lt : r.natDegree < f.natDegree := by omega
  have : Fact (Irreducible r) := ⟨hrirr⟩
  let K := AdjoinRoot r
  let α : K := AdjoinRoot.root r
  have hfinrank : Module.finrank (ZMod p) K = r.natDegree := by
    let hpb := AdjoinRoot.powerBasis hrirr.ne_zero
    rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
    exact AdjoinRoot.powerBasis_dim hrirr.ne_zero
  have : Module.Finite (ZMod p) K :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hrirr.ne_zero).basis
  have : Finite K := Module.finite_of_finite (ZMod p)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ r.natDegree := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hfinrank] at h1
    exact h1
  have hcardU : Fintype.card Kˣ = p ^ r.natDegree - 1 := by
    rw [Fintype.card_units, hcardK]
  have hα_root_r : aeval α r = 0 := by
    change eval₂ (AdjoinRoot.of r) (AdjoinRoot.root r) r = 0
    exact AdjoinRoot.eval₂_root r
  have hα_full : α ^ (p ^ f.natDegree) = α := by
    rcases hrf.trans hdvd_full with ⟨s, hs⟩
    have hev := congrArg (aeval α) hs
    rw [map_sub, map_pow, aeval_X, map_mul, hα_root_r, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hx_full : ∀ x : K, x ^ (p ^ f.natDegree) = x := by
    intro x
    obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective x
    have hmk : AdjoinRoot.mk r t = aeval α t := (AdjoinRoot.aeval_eq t).symm
    rw [hmk, aeval_pow_prime_pow, hα_full]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ζ = p ^ r.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcardU]
  have hζ_pow : ζ ^ (p ^ f.natDegree - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hne : (ζ : K) ≠ 0 := ζ.ne_zero
    have hge : 1 ≤ p ^ f.natDegree := Nat.one_le_pow _ _ hp.out.pos
    have hmul : (ζ : K) ^ (p ^ f.natDegree - 1) * (ζ : K) = (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hge]
      exact hx_full (ζ : K)
    exact mul_right_cancel₀ hne (by simpa using hmul)
  have hdvd_pow : p ^ r.natDegree - 1 ∣ p ^ f.natDegree - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hm_dvd_d : r.natDegree ∣ f.natDegree :=
    dvd_of_pow_sub_one_dvd hp.out.two_le hr_pos hdvd_pow
  have hquot_gt1 : 1 < f.natDegree / r.natDegree := by
    rcases hm_dvd_d with ⟨k, hk⟩
    have hk_eq : f.natDegree / r.natDegree = k := by
      rw [hk, Nat.mul_div_cancel_left _ hr_pos]
    rw [hk_eq]
    by_contra hk_le
    have hk1 : k ≤ 1 := by omega
    have : f.natDegree ≤ r.natDegree := by
      rw [hk]; exact (Nat.mul_le_mul_left r.natDegree hk1).trans (by rw [mul_one])
    omega
  obtain ⟨q, hq_prime, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd (by omega : f.natDegree / r.natDegree ≠ 1)
  have hq_dvd_d : q ∣ f.natDegree := hq_dvd_quot.trans (Nat.div_dvd_of_dvd hm_dvd_d)
  have hm_dvd_dq : r.natDegree ∣ f.natDegree / q := by
    rcases hm_dvd_d with ⟨k, hk⟩
    have hk_eq : f.natDegree / r.natDegree = k := by rw [hk, Nat.mul_div_cancel_left _ hr_pos]
    rw [hk_eq] at hq_dvd_quot
    rcases hq_dvd_quot with ⟨l, rfl⟩
    refine ⟨l, ?_⟩
    rw [hk, show r.natDegree * (q * l) = q * (r.natDegree * l) by ring,
      Nat.mul_div_cancel_left _ hq_prime.pos]
  have hα_sub : α ^ (p ^ (f.natDegree / q)) = α := by
    by_cases hα0 : α = 0
    · rw [hα0, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    · let uα : Kˣ := Units.mk0 α hα0
      have hu_pow : uα ^ (p ^ r.natDegree - 1) = 1 := by
        rw [← hcardU]; exact pow_card_eq_one
      have hdvd_sub : p ^ r.natDegree - 1 ∣ p ^ (f.natDegree / q) - 1 :=
        pow_sub_one_dvd_pow_sub_one hm_dvd_dq
      rcases hdvd_sub with ⟨t, ht⟩
      have hu_sub : uα ^ (p ^ (f.natDegree / q) - 1) = 1 := by
        rw [ht, pow_mul, hu_pow, one_pow]
      have hval := congrArg (fun u : Kˣ => (u : K)) hu_sub
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
      have hval' : α ^ (p ^ (f.natDegree / q) - 1) = 1 := by simpa [uα] using hval
      have hge : 1 ≤ p ^ (f.natDegree / q) := Nat.one_le_pow _ _ hp.out.pos
      calc α ^ (p ^ (f.natDegree / q))
          = α ^ (p ^ (f.natDegree / q) - 1) * α := by rw [← pow_succ, Nat.sub_add_cancel hge]
        _ = 1 * α := by rw [hval']
        _ = α := one_mul α
  have hr_dvd_sub : r ∣ X ^ (p ^ (f.natDegree / q)) - X := by
    have hker : aeval α ((X : (ZMod p)[X]) ^ (p ^ (f.natDegree / q)) - X) = 0 := by
      rw [map_sub, map_pow, aeval_X, hα_sub, sub_self]
    have hmk0 : AdjoinRoot.mk r (X ^ (p ^ (f.natDegree / q)) - X) = 0 := by
      rw [← AdjoinRoot.aeval_eq]; exact hker
    exact AdjoinRoot.mk_eq_zero.mp hmk0
  obtain ⟨u, v, huv⟩ := hcop q hq_prime hq_dvd_d
  have hr_dvd_one : r ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd_sub u) (dvd_mul_of_dvd_right hrf v)
  exact hrirr.not_isUnit (isUnit_of_dvd_one hr_dvd_one)


private lemma natDegree_map_eq_of_lc_ne {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (P : R[X]) (hlc : φ P.leadingCoeff ≠ 0) :
    (P.map φ).natDegree = P.natDegree :=
  le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rwa [Polynomial.coeff_map, Polynomial.coeff_natDegree]))

theorem irreducible_int_of_map_zmod {p : ℕ} [hp : Fact p.Prime] {Q : ℤ[X]}
    (hprim : Q.IsPrimitive)
    (hlc : (Q.leadingCoeff : ZMod p) ≠ 0)
    (hirr : Irreducible (Q.map (Int.castRingHom (ZMod p)))) :
    Irreducible Q := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hdeg_eq : (Q.map φ).natDegree = Q.natDegree :=
    natDegree_map_eq_of_lc_ne φ Q hlc
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero, Int.cast_zero] at hlc; exact hlc rfl
  have hdeg_pos : 0 < Q.natDegree := by
    rw [← hdeg_eq]
    by_contra h0
    have h0' : (Q.map φ).natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0'
    have hc0 : c ≠ 0 := fun h => hirr.ne_zero (by rw [← hc, h, map_zero])
    exact hirr.not_isUnit (hc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
  refine ⟨?_, ?_⟩
  · intro hQu
    have := Polynomial.natDegree_eq_zero_of_isUnit hQu
    omega
  · intro A B hAB
    have hmap : Q.map φ = A.map φ * B.map φ := by rw [hAB, Polynomial.map_mul]
    have hlc_mul : Q.leadingCoeff = A.leadingCoeff * B.leadingCoeff := by
      rw [hAB, Polynomial.leadingCoeff_mul]
    have hlc_A : (A.leadingCoeff : ZMod p) ≠ 0 := by
      intro h0; apply hlc; rw [hlc_mul, Int.cast_mul, h0, zero_mul]
    have hlc_B : (B.leadingCoeff : ZMod p) ≠ 0 := by
      intro h0; apply hlc; rw [hlc_mul, Int.cast_mul, h0, mul_zero]
    rcases hirr.isUnit_or_isUnit hmap with hAu | hBu
    · left
      have hAdeg : A.natDegree = 0 := by
        rw [← natDegree_map_eq_of_lc_ne φ A hlc_A]
        exact Polynomial.natDegree_eq_zero_of_isUnit hAu
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hAdeg
      have hcdvd : c ∣ Q.content := by
        rw [Polynomial.dvd_content_iff_C_dvd]
        exact ⟨B, hAB⟩
      have hcu : IsUnit c := isUnit_of_dvd_one (by rwa [hprim.content_eq_one] at hcdvd)
      exact Polynomial.isUnit_C.mpr hcu
    · right
      have hBdeg : B.natDegree = 0 := by
        rw [← natDegree_map_eq_of_lc_ne φ B hlc_B]
        exact Polynomial.natDegree_eq_zero_of_isUnit hBu
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hBdeg
      have hcdvd : c ∣ Q.content := by
        rw [Polynomial.dvd_content_iff_C_dvd]
        exact ⟨A, by rw [hAB, mul_comm]⟩
      have hcu : IsUnit c := isUnit_of_dvd_one (by rwa [hprim.content_eq_one] at hcdvd)
      exact Polynomial.isUnit_C.mpr hcu


noncomputable def listToPolyZ : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * listToPolyZ cs

noncomputable def listToPolyZMod (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: cs => Polynomial.C (c : ZMod p) + Polynomial.X * listToPolyZMod p cs

def polyTrim : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => if c == 0 then [] else [c]
    | rest => c :: rest

def polyAddMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (· % p)
  | as, [] => as.map (· % p)
  | a :: as, b :: bs => ((a + b) % p) :: polyAddMod p as bs

def polySubMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (fun b => (p - b % p) % p)
  | as, [] => as.map (· % p)
  | a :: as, b :: bs => ((a % p + p - b % p) % p) :: polySubMod p as bs

def polyScaleMod (p : ℕ) (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((s * a) % p) :: polyScaleMod p s as

def polyMulMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => polyAddMod p (polyScaleMod p a bs) (0 :: polyMulMod p as bs)

def natPowMod (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e' + 1 =>
    let half := natPowMod a ((e' + 1) / 2) m
    let sq := (half * half) % m
    if (e' + 1) % 2 == 1 then (sq * (a % m)) % m else sq
termination_by e

def polyModRevAux (p invLc : ℕ) (fRev : List ℕ) (flen : ℕ) : ℕ → List ℕ → List ℕ
  | 0, rRev => rRev
  | fuel + 1, rRev =>
    match rRev with
    | [] => []
    | c :: rest =>
      if rRev.length < flen then rRev
      else if c % p == 0 then polyModRevAux p invLc fRev flen fuel rest
      else
        let q := ((c % p) * invLc) % p
        let rec subAligned : List ℕ → List ℕ → List ℕ
          | xs, [] => xs
          | [], _ => []
          | x :: xs, y :: ys => ((x % p + p - (q * (y % p)) % p) % p) :: subAligned xs ys
        match subAligned rRev fRev with
        | [] => []
        | _ :: tail => polyModRevAux p invLc fRev flen fuel tail

def polyMod (p invLc : ℕ) (a f : List ℕ) : List ℕ :=
  let fRev := (polyTrim f).reverse
  let aRev := (polyTrim a).reverse
  let rRev := polyModRevAux p invLc fRev fRev.length (aRev.length + 1) aRev
  polyTrim rRev.reverse

def polyPowMod (p invLc : ℕ) (g : List ℕ) (e : ℕ) (f : List ℕ) : List ℕ :=
  match e with
  | 0 => polyMod p invLc [1] f
  | e' + 1 => polyMod p invLc (polyMulMod p (polyPowMod p invLc g e' f) g) f

def polyFrobIter (p invLc : ℕ) (f : List ℕ) : ℕ → List ℕ
  | 0 => polyMod p invLc [0, 1] f
  | k + 1 => polyPowMod p invLc (polyFrobIter p invLc f k) p f

def listIntToMod (p : ℕ) (cs : List ℤ) : List ℕ :=
  cs.map (fun c => ((c % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat)

def listGcdAbs (cs : List ℤ) : ℕ :=
  cs.foldl (fun g c => Nat.gcd g c.natAbs) 0

def checkPrimeDivsCovered (d : ℕ) (primeDivs : List ℕ) : Bool :=
  primeDivs.all (fun r => 2 ≤ r) &&
  (List.range (d + 1)).all (fun q =>
    if 2 ≤ q && d % q == 0 then primeDivs.any (fun r => q % r == 0) else true)

def checkRabinCert (p invLc : ℕ) (cs : List ℤ) (witnesses : List (ℕ × List ℕ)) : Bool :=
  let f := polyTrim (listIntToMod p cs)
  let d := f.length - 1
  let lc := f.getLastD 0
  let primeDivs := witnesses.map Prod.fst
  (1 ≤ d) &&
  (f.length == cs.length) &&
  (listGcdAbs cs == 1) &&
  ((lc * invLc) % p == 1) &&
  (polyFrobIter p invLc f d == polyMod p invLc [0, 1] f) &&
  checkPrimeDivsCovered d primeDivs &&
  witnesses.all (fun (q, u) =>
    let r := polySubMod p (polyFrobIter p invLc f (d / q)) [0, 1]
    polyMod p invLc (polyMulMod p u r) f == polyMod p invLc [1] f)


private lemma listToPolyZMod_polyTrim (p : ℕ) (xs : List ℕ) :
    listToPolyZMod p (polyTrim xs) = listToPolyZMod p xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyTrim]
    split
    · next h =>
      by_cases hc : c = 0
      · subst hc; simp [listToPolyZMod, ← ih, h]
      · simp [hc, listToPolyZMod, ← ih, h]
    · next rest h =>
      simp [listToPolyZMod, ← ih]

private lemma listToPolyZMod_map_mod (p : ℕ) (xs : List ℕ) :
    listToPolyZMod p (xs.map (· % p)) = listToPolyZMod p xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listToPolyZMod, ZMod.natCast_mod, ih]

private lemma listToPolyZMod_polyAddMod (p : ℕ) (as bs : List ℕ) :
    listToPolyZMod p (polyAddMod p as bs) = listToPolyZMod p as + listToPolyZMod p bs := by
  induction as generalizing bs with
  | nil => simp [polyAddMod, listToPolyZMod, listToPolyZMod_map_mod]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAddMod, listToPolyZMod, listToPolyZMod_map_mod]
    | cons b bs =>
      simp only [polyAddMod, listToPolyZMod, ZMod.natCast_mod, Nat.cast_add, map_add, ih]
      ring

private lemma listToPolyZMod_polySubMod (p : ℕ) [NeZero p] (as bs : List ℕ) :
    listToPolyZMod p (polySubMod p as bs) = listToPolyZMod p as - listToPolyZMod p bs := by
  have hsub_cast : ∀ a b : ℕ, (((a % p + p - b % p) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
    intro a b
    have hlt : b % p < p := Nat.mod_lt b (NeZero.pos p)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : b % p ≤ a % p + p), Nat.cast_add,
      ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self, add_zero]
  have hneg_cast : ∀ b : ℕ, (((p - b % p) % p : ℕ) : ZMod p) = -(b : ZMod p) := by
    intro b
    have hlt : b % p < p := Nat.mod_lt b (NeZero.pos p)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : b % p ≤ p), ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  induction as generalizing bs with
  | nil =>
    simp only [polySubMod, listToPolyZMod, zero_sub]
    induction bs with
    | nil => simp [listToPolyZMod]
    | cons b bs ihb =>
      simp only [List.map_cons, listToPolyZMod, hneg_cast, map_neg, ihb]
      ring
  | cons a as ih =>
    cases bs with
    | nil => simp [polySubMod, listToPolyZMod, listToPolyZMod_map_mod]
    | cons b bs =>
      simp only [polySubMod, listToPolyZMod, hsub_cast, map_sub, ih]
      ring

private lemma listToPolyZMod_polyScaleMod (p s : ℕ) (as : List ℕ) :
    listToPolyZMod p (polyScaleMod p s as) = Polynomial.C (s : ZMod p) * listToPolyZMod p as := by
  induction as with
  | nil => simp [polyScaleMod, listToPolyZMod]
  | cons a as ih =>
    simp only [polyScaleMod, listToPolyZMod, ZMod.natCast_mod, Nat.cast_mul, map_mul, ih]
    ring

private lemma listToPolyZMod_polyMulMod (p : ℕ) (as bs : List ℕ) :
    listToPolyZMod p (polyMulMod p as bs) = listToPolyZMod p as * listToPolyZMod p bs := by
  induction as with
  | nil => simp [polyMulMod, listToPolyZMod]
  | cons a as ih =>
    simp only [polyMulMod, listToPolyZMod_polyAddMod, listToPolyZMod_polyScaleMod,
      listToPolyZMod, Nat.cast_zero, map_zero, zero_add, ih]
    ring

private lemma listToPolyZMod_append (p : ℕ) (as bs : List ℕ) :
    listToPolyZMod p (as ++ bs) = listToPolyZMod p as + Polynomial.X ^ as.length * listToPolyZMod p bs := by
  induction as with
  | nil => simp [listToPolyZMod]
  | cons a as ih =>
    simp only [List.cons_append, listToPolyZMod, ih, List.length_cons, pow_succ']
    ring

private lemma listToPolyZMod_reverse_cons (p : ℕ) (c : ℕ) (rest : List ℕ) :
    listToPolyZMod p (c :: rest).reverse =
      listToPolyZMod p rest.reverse + Polynomial.X ^ rest.length * Polynomial.C (c : ZMod p) := by
  rw [List.reverse_cons, listToPolyZMod_append, List.length_reverse]
  simp [listToPolyZMod]

private lemma listToPolyZMod_subAligned_reverse (p q : ℕ) [NeZero p] :
    ∀ (xs ys : List ℕ), ys.length ≤ xs.length →
      listToPolyZMod p (polyModRevAux.subAligned p q xs ys).reverse =
        listToPolyZMod p xs.reverse -
          Polynomial.X ^ (xs.length - ys.length) * Polynomial.C (q : ZMod p) * listToPolyZMod p ys.reverse := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen
    cases ys with
    | nil => simp [polyModRevAux.subAligned, listToPolyZMod]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys hlen
    cases ys with
    | nil => simp [polyModRevAux.subAligned, listToPolyZMod]
    | cons y ys =>
      simp only [polyModRevAux.subAligned, List.length_cons] at hlen ⊢
      have hlen' : ys.length ≤ xs.length := by omega
      rw [listToPolyZMod_reverse_cons, ih ys hlen', listToPolyZMod_reverse_cons,
        listToPolyZMod_reverse_cons]
      have hlen_sub : (polyModRevAux.subAligned p q xs ys).length = xs.length := by
        clear ih hlen
        induction xs generalizing ys with
        | nil => cases ys <;> simp [polyModRevAux.subAligned] at hlen' ⊢
        | cons a as iha =>
          cases ys with
          | nil => simp [polyModRevAux.subAligned]
          | cons b bs => simp [polyModRevAux.subAligned, iha bs (by simp at hlen'; omega)]
      rw [hlen_sub]
      have hcoef : (((x % p + p - (q * (y % p)) % p) % p : ℕ) : ZMod p) =
          (x : ZMod p) - (q : ZMod p) * (y : ZMod p) := by
        have hlt : (q * (y % p)) % p < p := Nat.mod_lt _ (NeZero.pos p)
        rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
          ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self, add_zero, Nat.cast_mul, ZMod.natCast_mod]
      rw [hcoef, map_sub, map_mul]
      have hexp : xs.length - ys.length + ys.length = xs.length := Nat.sub_add_cancel hlen'
      have hpow : (Polynomial.X : (ZMod p)[X]) ^ (xs.length - ys.length) * Polynomial.X ^ ys.length =
          Polynomial.X ^ xs.length := by rw [← pow_add, hexp]
      calc listToPolyZMod p xs.reverse -
              Polynomial.X ^ (xs.length - ys.length) * Polynomial.C (q : ZMod p) * listToPolyZMod p ys.reverse +
              Polynomial.X ^ xs.length * (Polynomial.C (x : ZMod p) - Polynomial.C (q : ZMod p) * Polynomial.C (y : ZMod p))
          = (listToPolyZMod p xs.reverse + Polynomial.X ^ xs.length * Polynomial.C (x : ZMod p)) -
            (Polynomial.X ^ (xs.length - ys.length) * Polynomial.C (q : ZMod p) * listToPolyZMod p ys.reverse +
              (Polynomial.X ^ (xs.length - ys.length) * Polynomial.X ^ ys.length) * Polynomial.C (q : ZMod p) * Polynomial.C (y : ZMod p)) := by
            rw [hpow]; ring
        _ = (listToPolyZMod p xs.reverse + Polynomial.X ^ xs.length * Polynomial.C (x : ZMod p)) -
            Polynomial.X ^ (xs.length + 1 - (ys.length + 1)) * Polynomial.C (q : ZMod p) *
              (listToPolyZMod p ys.reverse + Polynomial.X ^ ys.length * Polynomial.C (y : ZMod p)) := by
            rw [Nat.add_sub_add_right]; ring

private lemma polyModRevAux_dvd_sub (p invLc : ℕ) [NeZero p] (fRev : List ℕ)
    (hf_ne : fRev ≠ [])
    (hf_hd : ∀ c rest, fRev = c :: rest → ((c * invLc) % p = 1)) :
    ∀ (fuel : ℕ) (rRev : List ℕ),
      listToPolyZMod p fRev.reverse ∣
        listToPolyZMod p rRev.reverse -
          listToPolyZMod p (polyModRevAux p invLc fRev fRev.length fuel rRev).reverse := by
  intro fuel
  induction fuel with
  | zero =>
    intro rRev
    simp [polyModRevAux]
  | succ fuel ih =>
    intro rRev
    cases rRev with
    | nil => simp [polyModRevAux]
    | cons c rest =>
      simp only [polyModRevAux]
      split_ifs with hlt hc0
      · simp
      · have hcz : (c : ZMod p) = 0 := by
          rw [← ZMod.natCast_mod]; simp [beq_iff_eq.mp hc0]
        have heq : listToPolyZMod p (c :: rest).reverse = listToPolyZMod p rest.reverse := by
          rw [listToPolyZMod_reverse_cons, hcz, map_zero, mul_zero, add_zero]
        rw [heq]
        exact ih rest
      · cases hf : fRev with
        | nil =>
          exact (hf_ne hf).elim
        | cons fhd ftl =>
          have hlen_le : (fhd :: ftl).length ≤ (c :: rest).length := by
            rw [← hf]; exact not_lt.mp hlt
          let q := ((c % p) * invLc) % p
          have hstep := listToPolyZMod_subAligned_reverse p q (c :: rest) (fhd :: ftl) hlen_le
          have hlead0 : (((c % p + p - (q * (fhd % p)) % p) % p : ℕ) : ZMod p) = 0 := by
            have hinv : ((fhd * invLc : ℕ) : ZMod p) = 1 := by
              have h1 := hf_hd fhd ftl hf
              rw [← ZMod.natCast_mod, h1, Nat.cast_one]
            have hlt_mod : (q * (fhd % p)) % p < p := Nat.mod_lt _ (NeZero.pos p)
            rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
              ZMod.natCast_mod, ZMod.natCast_self, add_zero, Nat.cast_mul, ZMod.natCast_mod]
            simp only [ZMod.natCast_mod, Nat.cast_mul]
            have hmul : (c : ZMod p) * (invLc : ZMod p) * (fhd : ZMod p) =
                (c : ZMod p) * ((fhd * invLc : ℕ) : ZMod p) := by
              push_cast; ring
            rw [hmul, hinv, mul_one, sub_self]
          simp only [polyModRevAux.subAligned] at hstep ⊢
          set tail := polyModRevAux.subAligned p q rest ftl
          have htail_eq : listToPolyZMod p tail.reverse =
              listToPolyZMod p (c :: rest).reverse -
                Polynomial.X ^ ((c :: rest).length - (fhd :: ftl).length) * Polynomial.C (q : ZMod p) *
                  listToPolyZMod p (fhd :: ftl).reverse := by
            rw [← hstep, listToPolyZMod_reverse_cons, hlead0, map_zero, mul_zero, add_zero]
          have hih := ih tail
          rw [hf] at hih
          have hdvd1 : listToPolyZMod p (fhd :: ftl).reverse ∣
              listToPolyZMod p (c :: rest).reverse - listToPolyZMod p tail.reverse := by
            refine ⟨Polynomial.X ^ ((c :: rest).length - (fhd :: ftl).length) * Polynomial.C (q : ZMod p), ?_⟩
            rw [htail_eq]; ring
          have hcomb := dvd_add hdvd1 hih
          convert hcomb using 1
          ring

private lemma list_getLastD_append_singleton (xs : List ℕ) (c d : ℕ) :
    (xs ++ [c]).getLastD d = c := by
  induction xs generalizing d with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simpa [List.getLastD_cons] using ih d

private lemma polyMod_dvd_sub (p invLc : ℕ) [NeZero p] (a f : List ℕ)
    (hlc : (((polyTrim f).getLastD 0) * invLc) % p = 1) :
    listToPolyZMod p f ∣ listToPolyZMod p a - listToPolyZMod p (polyMod p invLc a f) := by
  unfold polyMod
  rw [listToPolyZMod_polyTrim]
  have hf_ne : (polyTrim f).reverse ≠ [] := by
    intro h0
    have htr : polyTrim f = [] := List.reverse_eq_nil_iff.mp h0
    rw [htr] at hlc
    simp at hlc
  have hf_hd : ∀ c rest, (polyTrim f).reverse = c :: rest → (c * invLc) % p = 1 := by
    intro c rest hrev
    have hlast : (polyTrim f).getLastD 0 = c := by
      have h1 : polyTrim f = rest.reverse ++ [c] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [h1, list_getLastD_append_singleton]
    rwa [← hlast]
  have h := polyModRevAux_dvd_sub p invLc (polyTrim f).reverse hf_ne hf_hd
    ((polyTrim a).reverse.length + 1) (polyTrim a).reverse
  simpa [List.reverse_reverse, listToPolyZMod_polyTrim] using h

private lemma polyPowMod_dvd_sub (p invLc : ℕ) [NeZero p] (g : List ℕ) (f : List ℕ)
    (hlc : (((polyTrim f).getLastD 0) * invLc) % p = 1) :
    ∀ e : ℕ, listToPolyZMod p f ∣
      (listToPolyZMod p g) ^ e - listToPolyZMod p (polyPowMod p invLc g e f) := by
  intro e
  induction e with
  | zero =>
    simp only [polyPowMod, pow_zero]
    have h1 : listToPolyZMod p [1] = 1 := by simp [listToPolyZMod]
    rw [← h1]
    exact polyMod_dvd_sub p invLc [1] f hlc
  | succ e' ih =>
    simp only [polyPowMod, pow_succ]
    set H := polyPowMod p invLc g e' f
    have hmul_mod : listToPolyZMod p f ∣
        listToPolyZMod p H * listToPolyZMod p g -
          listToPolyZMod p (polyMod p invLc (polyMulMod p H g) f) := by
      rw [← listToPolyZMod_polyMulMod]
      exact polyMod_dvd_sub p invLc (polyMulMod p H g) f hlc
    have hdecomp : (listToPolyZMod p g) ^ e' * listToPolyZMod p g -
        listToPolyZMod p (polyMod p invLc (polyMulMod p H g) f) =
        ((listToPolyZMod p g) ^ e' - listToPolyZMod p H) * listToPolyZMod p g +
        (listToPolyZMod p H * listToPolyZMod p g -
          listToPolyZMod p (polyMod p invLc (polyMulMod p H g) f)) := by
      ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left ih _) hmul_mod

private lemma polyFrobIter_dvd_sub (p invLc : ℕ) [NeZero p] (f : List ℕ)
    (hlc : (((polyTrim f).getLastD 0) * invLc) % p = 1) :
    ∀ k : ℕ, listToPolyZMod p f ∣
      (Polynomial.X : (ZMod p)[X]) ^ (p ^ k) - listToPolyZMod p (polyFrobIter p invLc f k) := by
  intro k
  induction k with
  | zero =>
    simp only [polyFrobIter, pow_zero, pow_one]
    have hX : listToPolyZMod p [0, 1] = (Polynomial.X : (ZMod p)[X]) := by
      simp [listToPolyZMod]
    rw [← hX]
    exact polyMod_dvd_sub p invLc [0, 1] f hlc
  | succ k ih =>
    simp only [polyFrobIter, pow_succ, pow_mul]
    set g := polyFrobIter p invLc f k
    have hpow_dvd : listToPolyZMod p f ∣
        ((Polynomial.X : (ZMod p)[X]) ^ (p ^ k)) ^ p - (listToPolyZMod p g) ^ p := by
      have hsub := sub_dvd_pow_sub_pow ((Polynomial.X : (ZMod p)[X]) ^ (p ^ k)) (listToPolyZMod p g) p
      exact ih.trans hsub
    have hstep := polyPowMod_dvd_sub p invLc g f hlc p
    have hcomb := dvd_add hpow_dvd hstep
    convert hcomb using 1
    ring

private lemma map_listToPolyZ_eq (p : ℕ) [NeZero p] (cs : List ℤ) :
    (listToPolyZ cs).map (Int.castRingHom (ZMod p)) = listToPolyZMod p (listIntToMod p cs) := by
  induction cs with
  | nil => simp [listToPolyZ, listToPolyZMod, listIntToMod]
  | cons c cs ih =>
    simp only [listToPolyZ, listIntToMod, List.map_cons, listToPolyZMod,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih]
    congr 2
    have hmod_nonneg : 0 ≤ (c % (p : ℤ) + (p : ℤ)) % (p : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne p))
    have hcast : ((((c % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat : ℕ) : ℤ) =
        (c % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have h1 : (((((c % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat : ℕ) : ZMod p)) =
        (((c % (p : ℤ) + (p : ℤ)) % (p : ℤ) : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, hcast]
    rw [h1]
    simp only [ZMod.intCast_mod, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    rfl

private lemma natDegree_listToPolyZMod_of_last_ne_zero (p : ℕ) [Fact p.Prime] :
    ∀ (xs : List ℕ), xs ≠ [] → ((xs.getLastD 0 : ℕ) : ZMod p) ≠ 0 →
      (listToPolyZMod p xs).natDegree = xs.length - 1 ∧
      (listToPolyZMod p xs).leadingCoeff = (xs.getLastD 0 : ZMod p) := by
  intro xs
  induction xs with
  | nil => intro h; exact (h rfl).elim
  | cons c cs ih =>
    intro _ hlast
    cases cs with
    | nil =>
      change ((c : ℕ) : ZMod p) ≠ 0 at hlast
      change (Polynomial.C (c : ZMod p) + Polynomial.X * 0).natDegree = 0 ∧
        (Polynomial.C (c : ZMod p) + Polynomial.X * 0).leadingCoeff = (c : ZMod p)
      rw [mul_zero, add_zero, Polynomial.natDegree_C, Polynomial.leadingCoeff_C]
      exact ⟨rfl, rfl⟩
    | cons d ds =>
      have hne : d :: ds ≠ [] := List.cons_ne_nil d ds
      have hlast' : (((d :: ds).getLastD 0 : ℕ) : ZMod p) ≠ 0 := by
        simpa [List.getLastD_cons] using hlast
      obtain ⟨hdeg, hlc⟩ := ih hne hlast'
      have hp_ne : listToPolyZMod p (d :: ds) ≠ 0 := by
        intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hlast' hlc.symm
      have hXmul_ne : Polynomial.X * listToPolyZMod p (d :: ds) ≠ 0 :=
        mul_ne_zero Polynomial.X_ne_zero hp_ne
      have hXmul_deg : (Polynomial.X * listToPolyZMod p (d :: ds)).natDegree =
          (listToPolyZMod p (d :: ds)).natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp_ne, Polynomial.natDegree_X, add_comm]
      have hC_lt : (Polynomial.C (c : ZMod p)).natDegree <
          (Polynomial.X * listToPolyZMod p (d :: ds)).natDegree := by
        rw [Polynomial.natDegree_C, hXmul_deg]; omega
      have hgoal_eq : listToPolyZMod p (c :: d :: ds) =
          Polynomial.C (c : ZMod p) + Polynomial.X * listToPolyZMod p (d :: ds) := rfl
      rw [hgoal_eq]
      constructor
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hC_lt, hXmul_deg, hdeg]
        simp
      · rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hC_lt),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hlc]
        simp

lemma natDegree_listToPolyZ_le (cs : List ℤ) :
    (listToPolyZ cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [listToPolyZ]
  | cons c cs ih =>
    cases cs with
    | nil => simp [listToPolyZ]
    | cons d ds =>
      have hgoal : listToPolyZ (c :: d :: ds) = Polynomial.C c + Polynomial.X * listToPolyZ (d :: ds) := rfl
      rw [hgoal]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · by_cases h0 : listToPolyZ (d :: ds) = 0
        · rw [h0, mul_zero, natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
          simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
          omega

private lemma listGcdAbs_eq_one_imp_primitive (cs : List ℤ) (h : listGcdAbs cs = 1) :
    (listToPolyZ cs).IsPrimitive := by
  have hfold_dvd : ∀ (xs : List ℤ) (g : ℕ) (d : ℕ),
      d ∣ g → (∀ x ∈ xs, (d : ℤ) ∣ x) → d ∣ xs.foldl (fun acc c => Nat.gcd acc c.natAbs) g := by
    intro xs
    induction xs with
    | nil => intro g d hdg _; exact hdg
    | cons x xs ih =>
      intro g d hdg hall
      simp only [List.foldl_cons]
      refine ih (Nat.gcd g x.natAbs) d ?_ (fun y hy => hall y (List.mem_cons_of_mem x hy))
      refine Nat.dvd_gcd hdg ?_
      have hx : (d : ℤ) ∣ x := hall x List.mem_cons_self
      exact Int.ofNat_dvd_left.mp hx
  have hcoeff_mem : ∀ (xs : List ℤ) (x : ℤ), x ∈ xs → ∃ i : ℕ, (listToPolyZ xs).coeff i = x := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons c cs ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨0, by simp [listToPolyZ]⟩
      · obtain ⟨i, hi⟩ := ih x hx'
        refine ⟨i + 1, ?_⟩
        rw [listToPolyZ, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          zero_add, Polynomial.coeff_X_mul, hi]
  rw [Polynomial.isPrimitive_iff_content_eq_one]
  have hcont_dvd : (listToPolyZ cs).content.natAbs ∣ listGcdAbs cs := by
    unfold listGcdAbs
    refine hfold_dvd cs 0 _ (dvd_zero _) fun x hx => ?_
    obtain ⟨i, hi⟩ := hcoeff_mem cs x hx
    have h1 : (listToPolyZ cs).content ∣ (listToPolyZ cs).coeff i :=
      Polynomial.content_dvd_coeff i
    rw [hi] at h1
    exact Int.ofNat_dvd_left.mpr (Int.natAbs_dvd_natAbs.mpr h1)
  rw [h] at hcont_dvd
  have habs1 : (listToPolyZ cs).content.natAbs = 1 := Nat.eq_one_of_dvd_one hcont_dvd
  have hnorm : normalize (listToPolyZ cs).content = (listToPolyZ cs).content :=
    Polynomial.normalize_content
  rcases Int.natAbs_eq_iff.mp habs1 with hc | hc
  · exact hc
  · exfalso; rw [hc] at hnorm; exact absurd hnorm (by decide)

theorem irreducible_of_checkRabinCert {p invLc : ℕ} (hp : p.Prime)
    (cs : List ℤ) (witnesses : List (ℕ × List ℕ))
    (hcert : checkRabinCert p invLc cs witnesses = true) :
    Irreducible (listToPolyZ cs) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold checkRabinCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hd_pos, hlen_eq⟩, hgcd1⟩, hlc_inv⟩, hfrob_full⟩, hdivs⟩, hwit⟩
  set f := polyTrim (listIntToMod p cs)
  set d := f.length - 1
  have hf_ne : f ≠ [] := by
    intro h0
    have : d = 0 := by simp [d, h0]
    omega
  have hlc_ne : ((f.getLastD 0 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((f.getLastD 0 * invLc : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hlc_inv, Nat.cast_one]
    rw [Nat.cast_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hmap : (listToPolyZ cs).map (Int.castRingHom (ZMod p)) = listToPolyZMod p f := by
    rw [map_listToPolyZ_eq, listToPolyZMod_polyTrim]
  obtain ⟨hf_deg, hf_lc⟩ := natDegree_listToPolyZMod_of_last_ne_zero p f hf_ne hlc_ne
  have hf_deg_d : (listToPolyZMod p f).natDegree = d := hf_deg
  have hQ_deg_le : (listToPolyZ cs).natDegree ≤ d := by
    have h1 := natDegree_listToPolyZ_le cs
    omega
  have hQ_deg_ge : d ≤ (listToPolyZ cs).natDegree := by
    rw [← hf_deg_d, ← hmap]
    exact Polynomial.natDegree_map_le
  have hQ_deg_eq : (listToPolyZ cs).natDegree = d := le_antisymm hQ_deg_le hQ_deg_ge
  have hQ_lc_ne : ((listToPolyZ cs).leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    have hcoeff : ((listToPolyZ cs).map (Int.castRingHom (ZMod p))).coeff d = 0 := by
      rw [Polynomial.coeff_map, ← hQ_deg_eq, Polynomial.coeff_natDegree]
      exact h0
    rw [hmap, ← hf_deg_d, Polynomial.coeff_natDegree, hf_lc] at hcoeff
    exact hlc_ne hcoeff
  have hprim : (listToPolyZ cs).IsPrimitive := listGcdAbs_eq_one_imp_primitive cs hgcd1
  have hlc_trim : ((polyTrim f).getLastD 0 * invLc) % p = 1 := by
    have hlast0 : f.getLastD 0 ≠ 0 := fun h => hlc_ne (by rw [h, Nat.cast_zero])
    have htr_id : ∀ xs : List ℕ, xs ≠ [] → xs.getLastD 0 ≠ 0 → polyTrim xs = xs := by
      intro xs
      induction xs with
      | nil => intro h; exact (h rfl).elim
      | cons a as ih =>
        intro _ hlast
        cases as with
        | nil =>
          change a ≠ 0 at hlast
          simp [polyTrim, hlast]
        | cons b bs =>
          have hlast' : (b :: bs).getLastD 0 ≠ 0 := by simpa [List.getLastD_cons] using hlast
          have hih := ih (List.cons_ne_nil b bs) hlast'
          change (match polyTrim (b :: bs) with | [] => if a == 0 then [] else [a] | rest => a :: rest) = a :: b :: bs
          rw [hih]
    rwa [htr_id f hf_ne hlast0]
  have hdvd_full : listToPolyZMod p f ∣ Polynomial.X ^ (p ^ (listToPolyZMod p f).natDegree) - Polynomial.X := by
    rw [hf_deg_d]
    have h1 := polyFrobIter_dvd_sub p invLc f hlc_trim d
    rw [hfrob_full] at h1
    have h2 := polyMod_dvd_sub p invLc [0, 1] f hlc_trim
    have hX : listToPolyZMod p [0, 1] = (Polynomial.X : (ZMod p)[X]) := by simp [listToPolyZMod]
    rw [hX] at h2
    have hcomb := dvd_sub h1 h2
    convert hcomb using 1
    ring
  have hcop : ∀ q : ℕ, q.Prime → q ∣ (listToPolyZMod p f).natDegree →
      IsCoprime (Polynomial.X ^ (p ^ ((listToPolyZMod p f).natDegree / q)) - Polynomial.X)
        (listToPolyZMod p f) := by
    intro q hq_prime hq_dvd
    rw [hf_deg_d] at hq_dvd ⊢
    unfold checkPrimeDivsCovered at hdivs
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      beq_iff_eq] at hdivs
    rcases hdivs with ⟨hall_ge2, hcov⟩
    have hq_le : q ≤ d := Nat.le_of_dvd hd_pos hq_dvd
    have hq_mem_range : q < d + 1 := by omega
    have hcov_q := hcov q hq_mem_range
    have hcond : 2 ≤ q ∧ d % q = 0 := ⟨hq_prime.two_le, Nat.mod_eq_zero_of_dvd hq_dvd⟩
    rw [ite_eq_left hcond, List.any_eq_true] at hcov_q
    obtain ⟨r, hr_mem, hr_dvd_q⟩ := hcov_q
    rw [beq_iff_eq] at hr_dvd_q
    have hr_ge2 : 2 ≤ r := hall_ge2 r hr_mem
    have hr_dvd : r ∣ q := Nat.dvd_of_mod_eq_zero hr_dvd_q
    have hr_eq : r = q := (hq_prime.eq_one_or_self_of_dvd r hr_dvd).resolve_left (by omega)
    subst hr_eq
    rw [List.mem_map] at hr_mem
    obtain ⟨⟨q', u⟩, hqu_mem, hq'_eq⟩ := hr_mem
    dsimp only at hq'_eq
    rw [hq'_eq] at hqu_mem
    rw [List.all_eq_true] at hwit
    have hwu := hwit (r, u) hqu_mem
    dsimp only at hwu
    rw [beq_iff_eq] at hwu
    set rem := polySubMod p (polyFrobIter p invLc f (d / r)) [0, 1]
    have h1 := polyMod_dvd_sub p invLc (polyMulMod p u rem) f hlc_trim
    rw [hwu] at h1
    have h2 := polyMod_dvd_sub p invLc [1] f hlc_trim
    have h1poly : listToPolyZMod p [1] = 1 := by simp [listToPolyZMod]
    rw [h1poly] at h2
    have h3 : listToPolyZMod p f ∣ listToPolyZMod p u * listToPolyZMod p rem - 1 := by
      rw [← listToPolyZMod_polyMulMod]
      have hcomb := dvd_sub h1 h2
      convert hcomb using 1
      ring
    have h4 : listToPolyZMod p f ∣
        (Polynomial.X ^ (p ^ (d / r)) - Polynomial.X) - listToPolyZMod p rem := by
      have hfrob := polyFrobIter_dvd_sub p invLc f hlc_trim (d / r)
      have hrem : listToPolyZMod p rem =
          listToPolyZMod p (polyFrobIter p invLc f (d / r)) - Polynomial.X := by
        rw [listToPolyZMod_polySubMod]
        simp [listToPolyZMod]
      rw [hrem]
      convert hfrob using 1
      ring
    rcases h3 with ⟨a, ha⟩
    rcases h4 with ⟨b, hb⟩
    refine ⟨listToPolyZMod p u, -(a + listToPolyZMod p u * b), ?_⟩
    have hrem_eq : listToPolyZMod p rem =
        (Polynomial.X ^ (p ^ (d / r)) - Polynomial.X) - listToPolyZMod p f * b := by
      linear_combination -hb
    rw [hrem_eq] at ha
    linear_combination ha
  have hirr_zmod : Irreducible (listToPolyZMod p f) :=
    irreducible_zmod_of_rabin (by rw [hf_deg]; exact hd_pos) hdvd_full hcop
  exact irreducible_int_of_map_zmod hprim hQ_lc_ne (hmap ▸ hirr_zmod)

def checkFrobChain (p invLc : ℕ) (f : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | [_] => true
  | g :: g' :: rest =>
    (polyPowMod p invLc g p f == g') && checkFrobChain p invLc f (g' :: rest)

def checkRabinCertChain (p invLc : ℕ) (cs : List ℤ)
    (frobChain : List (List ℕ)) (witnesses : List (ℕ × List ℕ)) : Bool :=
  let f := polyTrim (listIntToMod p cs)
  let d := f.length - 1
  let lc := f.getLastD 0
  let primeDivs := witnesses.map Prod.fst
  (1 ≤ d) &&
  (f.length == cs.length) &&
  (listGcdAbs cs == 1) &&
  ((lc * invLc) % p == 1) &&
  (frobChain.length == d + 1) &&
  (frobChain.getD 0 [] == polyMod p invLc [0, 1] f) &&
  checkFrobChain p invLc f frobChain &&
  (frobChain.getD d [] == polyMod p invLc [0, 1] f) &&
  checkPrimeDivsCovered d primeDivs &&
  witnesses.all (fun (q, u) =>
    let r := polySubMod p (frobChain.getD (d / q) []) [0, 1]
    polyMod p invLc (polyMulMod p u r) f == polyMod p invLc [1] f)

private lemma checkFrobChain_step (p invLc : ℕ) (f : List ℕ) :
    ∀ (chain : List (List ℕ)), checkFrobChain p invLc f chain = true →
      ∀ k, k + 1 < chain.length →
        chain.getD (k + 1) [] = polyPowMod p invLc (chain.getD k []) p f := by
  intro chain
  induction chain with
  | nil => intro h; simp [checkFrobChain] at h
  | cons g rest ih =>
    cases rest with
    | nil => intro _ k hk; simp at hk
    | cons g' rest' =>
      intro hchk k hk
      simp only [checkFrobChain, Bool.and_eq_true, beq_iff_eq] at hchk
      cases k with
      | zero => exact hchk.1.symm
      | succ k' =>
        exact ih hchk.2 k' (by simp only [List.length_cons] at hk ⊢; omega)

private lemma checkFrobChain_eq_polyFrobIter (p invLc : ℕ) (f : List ℕ)
    (chain : List (List ℕ)) (h0 : chain.getD 0 [] = polyMod p invLc [0, 1] f)
    (hchk : checkFrobChain p invLc f chain = true) :
    ∀ k < chain.length, chain.getD k [] = polyFrobIter p invLc f k := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    rw [checkFrobChain_step p invLc f chain hchk k hk, ih (by omega)]
    rfl

theorem irreducible_of_checkRabinCertChain {p invLc : ℕ} (hp : p.Prime)
    (cs : List ℤ) (frobChain : List (List ℕ)) (witnesses : List (ℕ × List ℕ))
    (hcert : checkRabinCertChain p invLc cs frobChain witnesses = true) :
    Irreducible (listToPolyZ cs) := by
  apply irreducible_of_checkRabinCert hp cs witnesses
  unfold checkRabinCertChain at hcert
  unfold checkRabinCert
  dsimp only at hcert ⊢
  set f := polyTrim (listIntToMod p cs)
  set d := f.length - 1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd1, hlen⟩, hgcd⟩, hlc⟩, hclen⟩, hc0⟩, hchain⟩, hcd⟩, hdivs⟩, hwits⟩ := hcert
  have hiter := checkFrobChain_eq_polyFrobIter p invLc f frobChain hc0 hchain
  refine ⟨⟨⟨⟨⟨⟨hd1, hlen⟩, hgcd⟩, hlc⟩, ?_⟩, hdivs⟩, ?_⟩
  · rw [← hiter d (by omega)]; exact hcd
  · rw [List.all_eq_true] at hwits ⊢
    intro ⟨q, u⟩ hmem
    have h1 := hwits (q, u) hmem
    dsimp only at h1 ⊢
    have hq_le : d / q ≤ d := Nat.div_le_self d q
    rwa [← hiter (d / q) (by omega)]

def checkMulModWit (p : ℕ) (f a b q c : List ℕ) : Bool :=
  polyTrim (polyMulMod p a b) == polyTrim (polyAddMod p (polyMulMod p q f) c)

private lemma checkMulModWit_dvd (p : ℕ) (f a b q c : List ℕ)
    (h : checkMulModWit p f a b q c = true) :
    listToPolyZMod p f ∣ listToPolyZMod p a * listToPolyZMod p b - listToPolyZMod p c := by
  unfold checkMulModWit at h
  rw [beq_iff_eq] at h
  have hpoly := congrArg (listToPolyZMod p) h
  rw [listToPolyZMod_polyTrim, listToPolyZMod_polyTrim, listToPolyZMod_polyMulMod,
    listToPolyZMod_polyAddMod, listToPolyZMod_polyMulMod] at hpoly
  exact ⟨listToPolyZMod p q, by rw [hpoly]; ring⟩

def checkPowTrace (p : ℕ) (f : List ℕ) :
    List (List ℕ × List ℕ × List ℕ × List ℕ) → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], e, _, acc, res => (e == 0) && (acc == res)
  | (cur', qCur, acc', qAcc) :: rest, e, cur, acc, res =>
    (0 < e) &&
    (if e % 2 == 1 then checkMulModWit p f acc cur qAcc acc' else acc == acc') &&
    (if e / 2 == 0 then true else checkMulModWit p f cur cur qCur cur') &&
    checkPowTrace p f rest (e / 2) cur' acc' res

private lemma checkPowTrace_dvd_sub (p : ℕ) (f : List ℕ) :
    ∀ (trace : List (List ℕ × List ℕ × List ℕ × List ℕ)) (e : ℕ) (cur acc res : List ℕ),
      checkPowTrace p f trace e cur acc res = true →
      listToPolyZMod p f ∣ listToPolyZMod p acc * (listToPolyZMod p cur) ^ e - listToPolyZMod p res := by
  intro trace
  induction trace with
  | nil =>
    intro e cur acc res h
    simp only [checkPowTrace, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons hd rest ih =>
    rcases hd with ⟨cur', qCur, acc', qAcc⟩
    intro e cur acc res h
    simp only [checkPowTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨he_pos, hacc⟩, hcur⟩, hrest⟩ := h
    have ih' := ih (e / 2) cur' acc' res hrest
    have hacc_dvd : listToPolyZMod p f ∣
        listToPolyZMod p acc * (listToPolyZMod p cur) ^ (e % 2) - listToPolyZMod p acc' := by
      split_ifs at hacc with hodd
      · have hmod : e % 2 = 1 := beq_iff_eq.mp hodd
        rw [hmod, pow_one]
        exact checkMulModWit_dvd p f acc cur qAcc acc' hacc
      · rw [beq_iff_eq] at hacc
        have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun hc => hodd (beq_iff_eq.mpr hc)
          omega
        rw [hmod, pow_zero, mul_one, hacc, sub_self]
        exact dvd_zero _
    have hcur_dvd : listToPolyZMod p f ∣
        ((listToPolyZMod p cur) ^ 2) ^ (e / 2) - (listToPolyZMod p cur') ^ (e / 2) := by
      split_ifs at hcur with hz
      · have h0 : e / 2 = 0 := beq_iff_eq.mp hz
        rw [h0, pow_zero, pow_zero, sub_self]; exact dvd_zero _
      · have hsq : listToPolyZMod p f ∣ (listToPolyZMod p cur) ^ 2 - listToPolyZMod p cur' := by
          rw [sq]; exact checkMulModWit_dvd p f cur cur qCur cur' hcur
        exact hsq.trans (sub_dvd_pow_sub_pow _ _ (e / 2))
    have he_eq : e = e % 2 + 2 * (e / 2) := by omega
    have hpow_split : (listToPolyZMod p cur) ^ e =
        (listToPolyZMod p cur) ^ (e % 2) * ((listToPolyZMod p cur) ^ 2) ^ (e / 2) := by
      conv_lhs => rw [he_eq, pow_add, pow_mul]
    have hdecomp : listToPolyZMod p acc * (listToPolyZMod p cur) ^ e - listToPolyZMod p res =
        (listToPolyZMod p acc * (listToPolyZMod p cur) ^ (e % 2) - listToPolyZMod p acc') *
          ((listToPolyZMod p cur) ^ 2) ^ (e / 2) +
        listToPolyZMod p acc' * (((listToPolyZMod p cur) ^ 2) ^ (e / 2) - (listToPolyZMod p cur') ^ (e / 2)) +
        (listToPolyZMod p acc' * (listToPolyZMod p cur') ^ (e / 2) - listToPolyZMod p res) := by
      rw [hpow_split]; ring
    rw [hdecomp]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hacc_dvd _) (dvd_mul_of_dvd_right hcur_dvd _)) ih'

def checkFrobTraceChain (p : ℕ) (f : List ℕ) :
    List (List ℕ) → List (List (List ℕ × List ℕ × List ℕ × List ℕ)) → Bool
  | [_], [] => true
  | g :: g' :: rest, tr :: trs =>
    checkPowTrace p f tr p g [1] g' && checkFrobTraceChain p f (g' :: rest) trs
  | _, _ => false

private lemma checkFrobTraceChain_dvd_sub (p : ℕ) (f : List ℕ) :
    ∀ (chain : List (List ℕ)) (traces : List (List (List ℕ × List ℕ × List ℕ × List ℕ))),
      checkFrobTraceChain p f chain traces = true →
      ∀ k, k + 1 < chain.length →
        listToPolyZMod p f ∣ (listToPolyZMod p (chain.getD k [])) ^ p - listToPolyZMod p (chain.getD (k + 1) []) := by
  intro chain
  induction chain with
  | nil => intro traces h; cases traces <;> simp [checkFrobTraceChain] at h
  | cons g rest ih =>
    cases rest with
    | nil => intro _ _ k hk; simp at hk
    | cons g' rest' =>
      intro traces hchk k hk
      cases traces with
      | nil => simp [checkFrobTraceChain] at hchk
      | cons tr trs =>
        simp only [checkFrobTraceChain, Bool.and_eq_true] at hchk
        cases k with
        | zero =>
          have htr := checkPowTrace_dvd_sub p f tr p g [1] g' hchk.1
          have h1 : listToPolyZMod p [1] = 1 := by simp [listToPolyZMod]
          simpa [h1] using htr
        | succ k' =>
          exact ih trs hchk.2 k' (by simp only [List.length_cons] at hk ⊢; omega)

private lemma checkFrobTraceChain_Xpow_dvd (p : ℕ) (f : List ℕ)
    (chain : List (List ℕ)) (traces : List (List (List ℕ × List ℕ × List ℕ × List ℕ)))
    (h0 : listToPolyZMod p f ∣ (Polynomial.X : (ZMod p)[X]) - listToPolyZMod p (chain.getD 0 []))
    (hchk : checkFrobTraceChain p f chain traces = true) :
    ∀ k < chain.length,
      listToPolyZMod p f ∣ (Polynomial.X : (ZMod p)[X]) ^ (p ^ k) - listToPolyZMod p (chain.getD k []) := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa [pow_zero, pow_one] using h0
  | succ k ih =>
    intro hk
    have hstep := checkFrobTraceChain_dvd_sub p f chain traces hchk k hk
    have hprev := ih (by omega)
    have hpow : listToPolyZMod p f ∣
        ((Polynomial.X : (ZMod p)[X]) ^ (p ^ k)) ^ p - (listToPolyZMod p (chain.getD k [])) ^ p :=
      hprev.trans (sub_dvd_pow_sub_pow _ _ p)
    have hcomb := dvd_add hpow hstep
    rw [pow_succ, pow_mul]
    convert hcomb using 1
    ring

def checkRabinCertTrace (p invLc : ℕ) (cs : List ℤ) (fLit q0 : List ℕ)
    (frobChain : List (List ℕ)) (traces : List (List (List ℕ × List ℕ × List ℕ × List ℕ)))
    (witnesses : List (ℕ × List ℕ × List ℕ)) : Bool :=
  let d := fLit.length - 1
  let lc := fLit.getLastD 0
  let primeDivs := witnesses.map Prod.fst
  (fLit == polyTrim (listIntToMod p cs)) &&
  (1 ≤ d) &&
  (fLit.length == cs.length) &&
  (listGcdAbs cs == 1) &&
  ((lc * invLc) % p == 1) &&
  (frobChain.length == d + 1) &&
  checkMulModWit p fLit [1] [0, 1] q0 (frobChain.getD 0 []) &&
  checkFrobTraceChain p fLit frobChain traces &&
  (frobChain.getD d [] == frobChain.getD 0 []) &&
  checkPrimeDivsCovered d primeDivs &&
  witnesses.all (fun (q, u, qWit) =>
    let r := polySubMod p (frobChain.getD (d / q) []) [0, 1]
    checkMulModWit p fLit u r qWit [1])

theorem irreducible_of_checkRabinCertTrace {p invLc : ℕ} (hp : p.Prime)
    (cs : List ℤ) (fLit q0 : List ℕ)
    (frobChain : List (List ℕ)) (traces : List (List (List ℕ × List ℕ × List ℕ × List ℕ)))
    (witnesses : List (ℕ × List ℕ × List ℕ))
    (hcert : checkRabinCertTrace p invLc cs fLit q0 frobChain traces witnesses = true) :
    Irreducible (listToPolyZ cs) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold checkRabinCertTrace at hcert
  dsimp only at hcert
  set d := fLit.length - 1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfEq, hd_pos⟩, hlen_eq⟩, hgcd1⟩, hlc_inv⟩, hclen⟩, hc0⟩, hchain⟩, hcd⟩, hdivs⟩, hwit⟩ := hcert
  have hf_ne : fLit ≠ [] := by intro h; simp [d, h] at hd_pos
  have hlc_ne : ((fLit.getLastD 0 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdv : p ∣ fLit.getLastD 0 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hmul0 : (fLit.getLastD 0 * invLc) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdv _)
    omega
  obtain ⟨hf_deg, hf_lc⟩ := natDegree_listToPolyZMod_of_last_ne_zero p fLit hf_ne hlc_ne
  have hf_deg_d : (listToPolyZMod p fLit).natDegree = d := hf_deg
  have hmap : (listToPolyZ cs).map (Int.castRingHom (ZMod p)) = listToPolyZMod p fLit := by
    rw [map_listToPolyZ_eq, ← listToPolyZMod_polyTrim, ← hfEq]
  have hQ_deg : (listToPolyZ cs).natDegree = d := by
    have h1 := natDegree_listToPolyZ_le cs
    have h2 : d ≤ (listToPolyZ cs).natDegree := by
      rw [← hf_deg_d, ← hmap]; exact Polynomial.natDegree_map_le
    omega
  have hQ_lc_ne : ((listToPolyZ cs).leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    have hcoeff : ((listToPolyZ cs).map (Int.castRingHom (ZMod p))).coeff d =
        ((listToPolyZ cs).leadingCoeff : ZMod p) := by
      rw [Polynomial.coeff_map, ← hQ_deg, Polynomial.coeff_natDegree]; rfl
    rw [hmap, ← hf_deg_d, Polynomial.coeff_natDegree, hf_lc] at hcoeff
    exact hlc_ne (hcoeff.trans h0)
  have hprim : (listToPolyZ cs).IsPrimitive := listGcdAbs_eq_one_imp_primitive cs hgcd1
  have h0_dvd : listToPolyZMod p fLit ∣ (Polynomial.X : (ZMod p)[X]) - listToPolyZMod p (frobChain.getD 0 []) := by
    have h := checkMulModWit_dvd p fLit [1] [0, 1] q0 (frobChain.getD 0 []) hc0
    have h1 : listToPolyZMod p [1] = 1 := by simp [listToPolyZMod]
    have hX : listToPolyZMod p [0, 1] = (Polynomial.X : (ZMod p)[X]) := by simp [listToPolyZMod]
    simpa [h1, hX] using h
  have hXpow := checkFrobTraceChain_Xpow_dvd p fLit frobChain traces h0_dvd hchain
  have hdvd_full : listToPolyZMod p fLit ∣ Polynomial.X ^ (p ^ (listToPolyZMod p fLit).natDegree) - Polynomial.X := by
    rw [hf_deg_d]
    have h1 := hXpow d (by omega)
    rw [hcd] at h1
    have hcomb := dvd_sub h1 h0_dvd
    convert hcomb using 1; ring
  have hcop : ∀ q : ℕ, q.Prime → q ∣ (listToPolyZMod p fLit).natDegree →
      IsCoprime (Polynomial.X ^ (p ^ ((listToPolyZMod p fLit).natDegree / q)) - Polynomial.X)
        (listToPolyZMod p fLit) := by
    intro q hq_prime hq_dvd
    rw [hf_deg_d] at hq_dvd ⊢
    unfold checkPrimeDivsCovered at hdivs
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hdivs
    rcases hdivs with ⟨hall_ge2, hcov⟩
    have hq_le : q ≤ d := Nat.le_of_dvd hd_pos hq_dvd
    have hcov_q := hcov q (by omega)
    have hcond : 2 ≤ q ∧ d % q = 0 := ⟨hq_prime.two_le, Nat.mod_eq_zero_of_dvd hq_dvd⟩
    rw [ite_eq_left hcond, List.any_eq_true] at hcov_q
    obtain ⟨r, hr_mem, hr_dvd_q⟩ := hcov_q
    rw [beq_iff_eq] at hr_dvd_q
    have hr_ge2 : 2 ≤ r := hall_ge2 r hr_mem
    have hr_eq : r = q := (hq_prime.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hr_dvd_q)).resolve_left (by omega)
    subst hr_eq
    rw [List.mem_map] at hr_mem
    obtain ⟨⟨q', u, qWit⟩, hqu_mem, hq'_eq⟩ := hr_mem
    dsimp only at hq'_eq; rw [hq'_eq] at hqu_mem
    rw [List.all_eq_true] at hwit
    have hwu := hwit (r, u, qWit) hqu_mem
    dsimp only at hwu
    set rem := polySubMod p (frobChain.getD (d / r) []) [0, 1]
    have h3 : listToPolyZMod p fLit ∣ listToPolyZMod p u * listToPolyZMod p rem - 1 := by
      have h := checkMulModWit_dvd p fLit u rem qWit [1] hwu
      have h1 : listToPolyZMod p [1] = 1 := by simp [listToPolyZMod]
      simpa [h1] using h
    have h4 : listToPolyZMod p fLit ∣
        (Polynomial.X ^ (p ^ (d / r)) - Polynomial.X) - listToPolyZMod p rem := by
      have hfrob := hXpow (d / r) (by have := Nat.div_le_self d r; omega)
      have hrem : listToPolyZMod p rem = listToPolyZMod p (frobChain.getD (d / r) []) - Polynomial.X := by
        rw [listToPolyZMod_polySubMod]; simp [listToPolyZMod]
      rw [hrem]; convert hfrob using 1; ring
    rcases h3 with ⟨a, ha⟩; rcases h4 with ⟨b, hb⟩
    refine ⟨listToPolyZMod p u, -(a + listToPolyZMod p u * b), ?_⟩
    have hrem_eq : listToPolyZMod p rem =
        (Polynomial.X ^ (p ^ (d / r)) - Polynomial.X) - listToPolyZMod p fLit * b := by linear_combination -hb
    rw [hrem_eq] at ha; linear_combination ha
  have hirr_zmod : Irreducible (listToPolyZMod p fLit) :=
    irreducible_zmod_of_rabin (by rw [hf_deg]; exact hd_pos) hdvd_full hcop
  exact irreducible_int_of_map_zmod hprim hQ_lc_ne (hmap ▸ hirr_zmod)

theorem checkFrobTraceChain_append (p : ℕ) (f : List ℕ) :
    ∀ (xs : List (List ℕ)) (mid : List ℕ) (ys : List (List ℕ))
      (t1 t2 : List (List (List ℕ × List ℕ × List ℕ × List ℕ))),
      checkFrobTraceChain p f (xs ++ [mid]) t1 = true →
      checkFrobTraceChain p f (mid :: ys) t2 = true →
      checkFrobTraceChain p f (xs ++ mid :: ys) (t1 ++ t2) = true
  | [], _, _, [], _, _, h2 => h2
  | [], _, _, _ :: _, _, h1, _ => by simp [checkFrobTraceChain] at h1
  | _ :: rest, _, _, [], _, h1, _ => by cases rest <;> simp [checkFrobTraceChain] at h1
  | g :: rest, mid, ys, tr :: trs, t2, h1, h2 => by
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append, checkFrobTraceChain, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, by cases trs with | nil => exact h2 | cons _ _ => simp [checkFrobTraceChain] at h1⟩
    | cons g' rest' =>
      simp only [List.cons_append, checkFrobTraceChain, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, checkFrobTraceChain_append p f (g' :: rest') mid ys trs t2 h1.2 h2⟩

def checkRabinCertTraceNoChain (p invLc : ℕ) (cs : List ℤ) (fLit q0 : List ℕ)
    (frobChain : List (List ℕ)) (witnesses : List (ℕ × List ℕ × List ℕ)) : Bool :=
  let d := fLit.length - 1
  let lc := fLit.getLastD 0
  let primeDivs := witnesses.map Prod.fst
  (fLit == polyTrim (listIntToMod p cs)) &&
  (1 ≤ d) &&
  (fLit.length == cs.length) &&
  (listGcdAbs cs == 1) &&
  ((lc * invLc) % p == 1) &&
  (frobChain.length == d + 1) &&
  checkMulModWit p fLit [1] [0, 1] q0 (frobChain.getD 0 []) &&
  (frobChain.getD d [] == frobChain.getD 0 []) &&
  checkPrimeDivsCovered d primeDivs &&
  witnesses.all (fun (q, u, qWit) =>
    let r := polySubMod p (frobChain.getD (d / q) []) [0, 1]
    checkMulModWit p fLit u r qWit [1])

theorem checkRabinCertTrace_of_split {p invLc : ℕ} (cs : List ℤ) (fLit q0 : List ℕ)
    (frobChain : List (List ℕ)) (traces : List (List (List ℕ × List ℕ × List ℕ × List ℕ)))
    (witnesses : List (ℕ × List ℕ × List ℕ))
    (hhead : checkRabinCertTraceNoChain p invLc cs fLit q0 frobChain witnesses = true)
    (hchain : checkFrobTraceChain p fLit frobChain traces = true) :
    checkRabinCertTrace p invLc cs fLit q0 frobChain traces witnesses = true := by
  unfold checkRabinCertTraceNoChain at hhead
  unfold checkRabinCertTrace
  dsimp only at hhead ⊢
  simp only [Bool.and_eq_true] at hhead ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hhead
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hchain⟩, h8⟩, h9⟩, h10⟩

end Trace86

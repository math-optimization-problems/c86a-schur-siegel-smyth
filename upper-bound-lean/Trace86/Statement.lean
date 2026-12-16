module

/-
Adapted from Tejasvi Singh Tomar's `schur-siegel-smyth-trace-bounds`
(https://github.com/tejasvi/schur-siegel-smyth-trace-bounds, commit d297559f38877ce52e6e6a27f15c44eb5590cf3b;
Apache License, Version 2.0). Modified by G. Du, 2026, for Lean 4.36.0; see NOTICE.
-/

public import AuxCommon.Basic

@[expose] public section


open Polynomial MeasureTheory Filter
open AuxCommon

namespace Trace86


noncomputable def lamL : ℝ := 901111277 / 500000000

noncomputable def lamU : ℝ := 81383685642728309283453 / 45035996273705240000000


noncomputable def pwLin (N : ℕ) (e G : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    if e k ≤ x ∧ x < e (k + 1) then (G k * (e (k + 1) - x) + G (k + 1) * (x - e k)) / (e (k + 1) - e k) else 0

noncomputable def slope (e G : ℕ → ℝ) (k : ℕ) : ℝ := (G (k + 1) - G k) / (e (k + 1) - e k)

noncomputable def slopeJump (N : ℕ) (e G : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i < N then slope e G i else 0) - (if 0 < i ∧ i ≤ N then slope e G (i - 1) else 0)

noncomputable def Hk (t : ℝ) : ℝ := t ^ 2 / 2 * Real.log |t| - 3 / 4 * t ^ 2

noncomputable def Lk (t : ℝ) : ℝ := t ^ 4 / 24 * Real.log |t| - 25 / 288 * t ^ 4

def PwLinClosedForm : Prop :=
  ∀ (N : ℕ) (e G : ℕ → ℝ), (∀ k < N, e k < e (k + 1)) → G 0 = 0 → G N = 0 →
    (∀ x : ℝ, ∫ y, Real.log |x - y| * pwLin N e G y =
        ∑ i ∈ Finset.range (N + 1), slopeJump N e G i * Hk (e i - x)) ∧
    (∫ x, ∫ y, Real.log |x - y| * pwLin N e G y * pwLin N e G x =
        ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          slopeJump N e G i * slopeJump N e G k * Lk (e i - e k))


noncomputable abbrev evalR (Q : ℤ[X]) (x : ℝ) : ℝ := (Q.map (Int.castRingHom ℝ)).eval x

def SmithThm15 : Prop :=
  ∀ a b : ℝ, 4 < b - a → ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ (Set.Icc a b)ᶜ = 0 →
    (∀ Q : ℤ[X], Q ≠ 0 → μ {x | evalR Q x = 0} = 0 ∧ Integrable (fun x => Real.log |evalR Q x|) μ ∧
      0 ≤ ∫ x, Real.log |evalR Q x| ∂μ) →
    ∃ R : ℕ → ℤ[X], Function.Injective R ∧
      (∀ k, Irreducible (R k) ∧ (R k).Monic ∧ ∀ z ∈ (toC (R k)).roots, z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b) ∧
      ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun k => ((toC (R k)).roots.map fun z => f z.re).sum / (R k).natDegree) atTop
          (nhds (∫ x, f x ∂μ))

def MinPrinciple : Prop :=
  ∀ a b : ℝ, a < b → ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ (Set.Icc a b)ᶜ = 0 →
    Continuous (fun z : ℂ => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ) →
    ∀ (m : ℕ) (Q : Fin m → ℤ[X]) (w : Fin m → ℝ), (∀ j, Q j ≠ 0) → (∀ j, 0 ≤ w j) →
      ∑ j, w j * (Q j).natDegree < 1 →
      (∀ x : ℝ, a ≤ x → x ≤ b → (∀ j, evalR (Q j) x ≠ 0) →
        0 ≤ (∫ y, Real.log |x - y| ∂μ) - ∑ j, w j * Real.log |evalR (Q j) x|) →
      ∀ z : ℂ, (∀ j, (toC (Q j)).eval z ≠ 0) →
        0 ≤ (∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ) - ∑ j, w j * Real.log ‖(toC (Q j)).eval z‖

end Trace86

module

/-
Adapted from Tejasvi Singh Tomar's `schur-siegel-smyth-trace-bounds-v4` (Apache License, Version 2.0).
Modified by G. Du, 2026, for Lean 4.36.0; see NOTICE for provenance and modifications.
-/

public import AuxCommon.Basic
import AuxCommon.Northcott

@[expose] public section

open Polynomial MeasureTheory Filter
open AuxCommon

namespace Trace86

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

end Trace86

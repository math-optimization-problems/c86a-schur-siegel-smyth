module

/-
Adapted from Tejasvi Singh Tomar's `schur-siegel-smyth-trace-bounds-v4` (Apache License, Version 2.0).
Modified by G. Du, 2026, for Lean 4.36.0; see NOTICE for provenance and modifications.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Lower-Bound Statement for the Schur-Siegel-Smyth Trace Constant (`C_86a`)

For a totally positive algebraic integer `α` with minimal polynomial `P ∈ ℤ[X]`
(up to sign), `traceP P` is the sum of its conjugates (`teorth/optimizationproblems`
constant `86a`).
-/

@[expose] public section

open Polynomial

namespace AuxCommon

/-- Maps an integer polynomial `P ∈ ℤ[X]` into `ℂ[X]` via the canonical cast. -/
noncomputable abbrev toC (P : ℤ[X]) : ℂ[X] :=
  P.map (Int.castRingHom ℂ)

/-- An irreducible positive-degree integer polynomial vanishing at `α`.
For integral `α`, it agrees with the monic minimal polynomial up to sign. -/
def IsMinpolyZ (P : ℤ[X]) (α : ℂ) : Prop :=
  Irreducible P ∧ 0 < P.natDegree ∧ aeval α P = 0

end AuxCommon

namespace Trace86

open AuxCommon

/-- Every complex root of `P` is a strictly positive real number. -/
def AllRootsPos (P : ℤ[X]) : Prop :=
  ∀ z ∈ (toC P).roots, 0 < z.re ∧ z.im = 0

/-- The trace of a polynomial `P ∈ ℤ[X]`, defined as the real part of the sum of its complex roots. -/
noncomputable def traceP (P : ℤ[X]) : ℝ :=
  ((toC P).roots.sum).re

/-- Totally positive algebraic integers `α` whose minimal polynomial satisfies `tr(α) ≤ B * deg(α)`. -/
def TPTraceLe (B : ℝ) : Set ℂ :=
  {α | IsIntegral ℤ α ∧ ∃ P : ℤ[X], IsMinpolyZ P α ∧ AllRootsPos P ∧ traceP P ≤ B * P.natDegree}

/-- Lower bound `C_86a ≥ 901112341 / 500000000 = 1.802224682`:
for every `ε > 0`, only finitely many totally positive algebraic integers `α`
satisfy `tr(α) ≤ (901112341 / 500000000 - ε) * deg(α)`. -/
theorem c86a_schur_siegel_smyth_lower_bound (ε : ℝ) (hε : 0 < ε) :
    (TPTraceLe ((901112341 : ℝ) / 500000000 - ε)).Finite := by
  sorry

end Trace86

module

/-
Adapted from Tejasvi Singh Tomar's `schur-siegel-smyth-trace-bounds`
(https://github.com/tejasvi/schur-siegel-smyth-trace-bounds, commit d297559f38877ce52e6e6a27f15c44eb5590cf3b;
Apache License, Version 2.0). Modified by G. Du, 2026, for Lean 4.36.0; see NOTICE.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Certified Upper Bound for the Schur-Siegel-Smyth Trace Constant (`C_86a`)

Challenge specification for `teorth/optimizationproblems` constant `86a` (the
Schur-Siegel-Smyth trace constant `C_86`). For a totally positive algebraic
integer `α` with minimal polynomial `P ∈ ℤ[X]`, `traceP P` is the sum of its
conjugates. States the unconditional infinitude theorem for
`TPTraceLe (1805479825440 / 1000000000000)`, establishing
`C_86 ≤ 1805479825440 / 1000000000000 = 1.80547982544`.
-/

@[expose] public section

open Polynomial

namespace AuxCommon

/-- Maps an integer polynomial `P ∈ ℤ[X]` into `ℂ[X]` via the canonical cast. -/
noncomputable abbrev toC (P : ℤ[X]) : ℂ[X] :=
  P.map (Int.castRingHom ℂ)

/-- `P` is a minimal polynomial of `α` over `ℤ`: irreducible, of positive degree, and vanishing at `α`. -/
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

/-- Unconditional upper bound `C_86 ≤ 1805479825440 / 1000000000000 = 1.80547982544`:
there are infinitely many totally positive algebraic integers `α` whose minimal
polynomial `P` satisfies `tr(α) ≤ (1805479825440 / 1000000000000) * deg(α)`. -/
theorem c86a_schur_siegel_smyth_upper_bound :
    (TPTraceLe ((1805479825440 : ℝ) / 1000000000000)).Infinite := by
  sorry

end Trace86

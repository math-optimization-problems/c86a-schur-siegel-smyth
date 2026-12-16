module

/-
Adapted from Tejasvi Singh Tomar's `schur-siegel-smyth-trace-bounds`
(https://github.com/tejasvi/schur-siegel-smyth-trace-bounds, commit d297559f38877ce52e6e6a27f15c44eb5590cf3b;
Apache License, Version 2.0). Modified by G. Du, 2026, for Lean 4.36.0; see NOTICE.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

open Polynomial

namespace AuxCommon

noncomputable abbrev toC (P : ℤ[X]) : ℂ[X] :=
  P.map (Int.castRingHom ℂ)

def IsMinpolyZ (P : ℤ[X]) (α : ℂ) : Prop :=
  Irreducible P ∧ 0 < P.natDegree ∧ aeval α P = 0

end AuxCommon

namespace Trace86

open AuxCommon

def AllRootsPos (P : ℤ[X]) : Prop :=
  ∀ z ∈ (toC P).roots, 0 < z.re ∧ z.im = 0

noncomputable def traceP (P : ℤ[X]) : ℝ :=
  ((toC P).roots.sum).re

def TPTraceLe (B : ℝ) : Set ℂ :=
  {α | IsIntegral ℤ α ∧ ∃ P : ℤ[X], IsMinpolyZ P α ∧ AllRootsPos P ∧ traceP P ≤ B * P.natDegree}

end Trace86

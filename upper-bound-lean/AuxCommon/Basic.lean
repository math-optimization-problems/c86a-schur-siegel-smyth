module

public import Mathlib
public import AuxCommon.ChallengeDefs

@[expose] public section


open Polynomial MeasureTheory

namespace AuxCommon

noncomputable def logPot (ν : Measure ℂ) (z : ℂ) : ℝ := ∫ y, Real.log ‖z - y‖ ∂ν

noncomputable def logEnergy (ν : Measure ℂ) : ℝ := ∫ z, logPot ν z ∂ν

def DiscBound (ν : Measure ℂ) (K : ℝ) : Prop :=
  ∀ (y : ℂ) (r : ℝ), 0 < r → r ≤ 1 → (ν (Metric.ball y r)).toReal ≤ K * r

def CompactSupp (ν : Measure ℂ) : Prop :=
  ∃ R : ℝ, ν (Metric.closedBall (0 : ℂ) R)ᶜ = 0

def EnergySmoothing : Prop :=
  ∀ (ν : Measure ℂ), IsProbabilityMeasure ν → ∀ K : ℝ, 0 < K → CompactSupp ν → DiscBound ν K →
    ∀ (n : ℕ) (α : Fin n → ℂ), 0 < n → Function.Injective α → ∀ r : ℝ, 0 < r → r ≤ 1 →
      (1 / (n : ℝ) ^ 2) * ∑ i, ∑ k ∈ Finset.univ.erase i, Real.log ‖α i - α k‖ + Real.log r / n - 2 * K * r
        ≤ (1 / (n : ℝ)) * ∑ i, (2 * logPot ν (α i) - logEnergy ν)

end AuxCommon

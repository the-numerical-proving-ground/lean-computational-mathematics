/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.UpwindWavePropagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equivalent views of the scalar upwind update

The pointwise finite-difference form, convex interpolation, and wave-jump
orientation use the already established upwind step and interface waves.
-/

namespace NumStability

/-- The positive-speed upwind step satisfies the one-sided pointwise
finite-difference equation. -/
theorem upwindPointForm
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (htime : 0 < timeStep) (hwidth : 0 < cellWidth)
    (hvelocity : 0 < velocity) :
    (positiveUpwindStep timeStep cellWidth velocity cellAverage i -
      cellAverage i) / timeStep +
      velocity * (cellAverage i - cellAverage (i - 1)) / cellWidth = 0 := by
  rw [positiveUpwindStep_eq_backward_difference timeStep cellWidth velocity cellAverage i hvelocity]
  field_simp
  ring

/-- Under, the positive-speed update is a convex combination of
the old current and left-neighbor states. -/
theorem upwindConvexCombination
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (hvelocity : 0 < velocity)
    (hcfl : IsPositiveUpwindCFL timeStep cellWidth velocity) :
    ∃ weight : ℝ, 0 ≤ weight ∧ weight ≤ 1 ∧
      positiveUpwindStep timeStep cellWidth velocity cellAverage i =
        weight * cellAverage (i - 1) + (1 - weight) * cellAverage i := by
  exact ⟨velocity * timeStep / cellWidth, hcfl.1, hcfl.2,
    positiveUpwindStep_eq_courant_weighted_average timeStep cellWidth velocity cellAverage i hvelocity⟩

/-- The two interface waves have the orientations used in the positive and
negative-speed propagation formulas. -/
theorem waveJumpOrientations (cellAverage : ℤ → ℝ) (i : ℤ) :
    leftWaveJump cellAverage i =
        cellAverage i - cellAverage (i - 1) ∧
      rightWaveJump cellAverage i =
        cellAverage (i + 1) - cellAverage i := ⟨rfl, rfl⟩

end NumStability

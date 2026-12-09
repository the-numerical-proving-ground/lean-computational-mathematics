/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.Cell
import Mathlib.Tactic.Linarith

/-!
# Noninteracting acoustics fans

For waves of the same speed magnitude entering a cell from its two faces,
their fronts remain ordered exactly when the travel-to-width ratio is at
most one half.
-/

namespace NumStability

/-- The right-going front from the left face has not crossed the left-going
front from the right face after one time step. -/
def IsREAFanNoninteracting
    (interface : ℤ → ℝ) (i : ℤ) (soundSpeed timeStep : ℝ) : Prop :=
  interface (i - 1) + soundSpeed * timeStep ≤
    interface i - soundSpeed * timeStep

/-- for a positive-width cell, noninteraction of the two
opposing acoustic fronts is equivalent to the half-Courant bound. -/
theorem rEAFanCFL
    (interface : ℤ → ℝ) (i : ℤ) (soundSpeed timeStep : ℝ)
    (hwidth : 0 < finiteVolumeCellWidth interface i) :
    IsREAFanNoninteracting interface i soundSpeed timeStep ↔
      soundSpeed * timeStep / finiteVolumeCellWidth interface i ≤ (1 / 2 : ℝ) := by
  rw [div_le_iff₀ hwidth]
  unfold IsREAFanNoninteracting finiteVolumeCellWidth
  constructor <;> intro h <;> linarith

end NumStability

/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.ScalarCourantNumber
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.SystemCourantNumber

/-!
# Courant numbers

The scalar three-point numerical cone reaches one cell width per time step.
 expresses the resulting speed bound as a dimensionless
Courant number. uses the greatest absolute characteristic
speed of a finite-dimensional system.
-/

namespace NumStability

/-- the one-cell-per-step speed-cone condition is exactly
that the scalar Courant number does not exceed one. This is the algebraic
CFL condition, separate from the general convergence-necessity theorem. -/
theorem courantNumbers
    (timeStep cellWidth velocity : ℝ)
    (_htime : 0 < timeStep) (hwidth : 0 < cellWidth) :
    scalarCourantNumber timeStep cellWidth velocity ≤ 1 ↔
      -cellWidth ≤ velocity * timeStep ∧
        velocity * timeStep ≤ cellWidth := by
  simp only [scalarCourantNumber, abs_div, abs_of_pos hwidth]
  rw [div_le_iff₀ hwidth]
  simpa only [one_mul] using (abs_le :
    |velocity * timeStep| ≤ cellWidth ↔
      -cellWidth ≤ velocity * timeStep ∧
        velocity * timeStep ≤ cellWidth)

/-- exposing the finite characteristic-speed maximum. -/
theorem systemCourantNumber_eq_scaled_max_speed
    {m : ℕ} [NeZero m] (timeStep cellWidth : ℝ) (speed : Fin m → ℝ)
    (_htime : 0 < timeStep) (_hwidth : 0 < cellWidth) :
    systemCourantNumber timeStep cellWidth speed =
      timeStep / cellWidth *
        Finset.univ.sup' (by exact ⟨0, Finset.mem_univ (0 : Fin m)⟩)
          (fun p => |speed p|) := rfl

end NumStability

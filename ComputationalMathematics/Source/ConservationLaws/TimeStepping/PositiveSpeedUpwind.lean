/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.CourantNumbers
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.FluxDifference
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.LpUpwindNecessity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive-speed upwind method

For a positive constant advection speed, the interface flux uses the left
cell value. The conservative update is a one-sided difference, and its
Courant form interpolates between the left and current old cell values.
-/

namespace NumStability

/-- Positive-speed upwind numerical flux at the left face of cell `i`. -/
def positiveUpwindInterfaceFlux
    (velocity : ℝ) (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  velocity * cellAverage (i - 1)

/-- The interface flux takes the old state on the upwind left. -/
theorem positiveSpeedUpwind
    (velocity : ℝ) (_hvelocity : 0 < velocity)
    (cellAverage : ℤ → ℝ) (i : ℤ) :
    positiveUpwindInterfaceFlux velocity cellAverage i =
      velocity * cellAverage (i - 1) := rfl

/-- The conservative step with the positive-speed upwind interface flux. -/
noncomputable def positiveUpwindStep
    (timeStep cellWidth velocity : ℝ) (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  conservativeFluxDifferenceUpdateInt (timeStep / cellWidth) cellAverage
    (positiveUpwindInterfaceFlux velocity cellAverage) i

/-- the positive-speed one-sided advection difference. -/
theorem positiveUpwindStep_eq_backward_difference
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (_hvelocity : 0 < velocity) :
    positiveUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        (cellAverage i - cellAverage (i - 1)) := by
  simp only [positiveUpwindStep,
    conservativeFluxDifferenceUpdateInt, smul_eq_mul,
    positiveUpwindInterfaceFlux, add_sub_cancel_right]
  ring

/-- the same update is a linear interpolation with Courant
weight on the preceding cell. -/
theorem positiveUpwindStep_eq_courant_weighted_average
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (hvelocity : 0 < velocity) :
    positiveUpwindStep timeStep cellWidth velocity cellAverage i =
      (velocity * timeStep / cellWidth) * cellAverage (i - 1) +
        (1 - velocity * timeStep / cellWidth) * cellAverage i := by
  rw [positiveUpwindStep_eq_backward_difference timeStep cellWidth velocity cellAverage i hvelocity]
  ring

/-- The displayed condition for the two interpolation weights. -/
def IsPositiveUpwindCFL
    (timeStep cellWidth velocity : ℝ) : Prop :=
  0 ≤ velocity * timeStep / cellWidth ∧
    velocity * timeStep / cellWidth ≤ 1

/-- For positive speed, time step and width, scalar CFL at most one gives
exactly the nonnegative Courant-weight condition. -/
theorem positiveUpwindCFL_of_courantNumber_le_one
    (timeStep cellWidth velocity : ℝ)
    (htime : 0 < timeStep) (hwidth : 0 < cellWidth)
    (hvelocity : 0 < velocity)
    (hcfl : scalarCourantNumber timeStep cellWidth velocity ≤ 1) :
    IsPositiveUpwindCFL timeStep cellWidth velocity := by
  have hnonneg : 0 ≤ velocity * timeStep / cellWidth :=
    div_nonneg (mul_nonneg hvelocity.le htime.le) hwidth.le
  refine ⟨hnonneg, ?_⟩
  simpa [scalarCourantNumber, abs_of_nonneg hnonneg]
    using hcfl


/-- with the stability definition referenced by its
local proof: positive-speed upwind is stable in the physical one-norm on
fixed-ratio positive mesh refinements exactly when its Courant weight is in
the unit interval. -/
theorem upwind_oneNorm_refinementStable_iff_cfl
    (speed ratio : ℝ) (hspeed : 0 < speed) (hratio : 0 < ratio) :
    IsLpUpwindOneNormRefinementStable speed ratio ↔
      0 ≤ speed * ratio ∧ speed * ratio ≤ 1 :=
  lpUpwindOneNormRefinementStable_iff_cfl speed ratio hspeed hratio

end NumStability

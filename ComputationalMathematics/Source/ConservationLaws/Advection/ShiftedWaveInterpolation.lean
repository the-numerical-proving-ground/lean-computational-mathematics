/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.ModifiedUpwind
import Mathlib.Tactic.Linarith

/-!
# Interpolation form

For Courant number between one and two, the method linearly
interpolates between the cell one place left and the cell two places left.
-/

namespace NumStability

/-- the two interpolation weights are nonnegative,
sum to one, and give exactly the modified upwind update. -/
theorem shiftedWaveInterpolationInterpolation
    (speed timeStep cellWidth priorLeft left current : ℝ)
    (hspeed : 0 < speed) (hwidth : 0 < cellWidth)
    (hlower : 1 ≤ speed * timeStep / cellWidth)
    (hupper : speed * timeStep / cellWidth ≤ 2) :
    let courant := speed * timeStep / cellWidth
    modifiedUpwindStep speed timeStep cellWidth
        priorLeft left current =
        (2 - courant) * left + (courant - 1) * priorLeft ∧
      0 ≤ 2 - courant ∧
      0 ≤ courant - 1 ∧
      (2 - courant) + (courant - 1) = 1 := by
  dsimp only
  rw [modifiedUpwind speed timeStep cellWidth priorLeft left current
    hspeed hwidth.ne']
  constructor
  · ring
  constructor
  · linarith
  constructor
  · linarith
  · ring

end NumStability

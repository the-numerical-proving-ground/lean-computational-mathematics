/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.ModifiedUpwind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Waves traveling one to two cells

At a Courant number between one and two, the wave at the near face
crosses the whole target cell. The wave one face farther left travels
the remaining fraction into it, leaving two constant regions.
-/

namespace NumStability

/-- The two constant regions in the target cell after waves travel
between one and two widths. -/
noncomputable def twoCellWaveAverage
    (speed timeStep cellWidth priorLeft left : ℝ) : ℝ :=
  ((speed * timeStep - cellWidth) * priorLeft +
    (2 * cellWidth - speed * timeStep) * left) / cellWidth

/-- The traveled lengths of the two regions are nonnegative and sum
to one cell width. -/
theorem twoCellWave_regionLengths
    (speed timeStep cellWidth : ℝ)
    (hlower : cellWidth ≤ speed * timeStep)
    (hupper : speed * timeStep ≤ 2 * cellWidth) :
    0 ≤ speed * timeStep - cellWidth ∧
      0 ≤ 2 * cellWidth - speed * timeStep ∧
      (speed * timeStep - cellWidth) +
        (2 * cellWidth - speed * timeStep) = cellWidth := by
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · ring

/-- the full near-wave crossing and partial far-wave
crossing give exactly the modified upwind method. -/
theorem waveTravel
    (speed timeStep cellWidth priorLeft left current : ℝ)
    (hwidth : 0 < cellWidth)
    (hlower : cellWidth ≤ speed * timeStep)
    (hupper : speed * timeStep ≤ 2 * cellWidth) :
    twoCellWaveAverage speed timeStep cellWidth priorLeft left =
      modifiedUpwindStep speed timeStep cellWidth
        priorLeft left current := by
  have _ := twoCellWave_regionLengths speed timeStep
    cellWidth hlower hupper
  have hne : cellWidth ≠ 0 := ne_of_gt hwidth
  unfold twoCellWaveAverage modifiedUpwindStep
  field_simp
  ring

end NumStability

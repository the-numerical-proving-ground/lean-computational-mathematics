/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.PositiveSpeedUpwind
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.Examples.CFLUnitShift

/-!
# Unit-CFL exact cell shift

The positive-speed upwind method moves one cell value to its right when
the transport distance during a step equals the uniform cell width.
The existing translated-cell-average theorem identifies that shift with
the exact cell averages of the advected profile.
-/

namespace NumStability

/-- At positive-speed unit CFL, the source's upwind step is an exact
one-cell shift of arbitrary cell values. -/
theorem godunovUnitCFLUnitShift
    (speed timeStep cellWidth : ℝ)
    (hspeed : 0 < speed) (hwidth : 0 < cellWidth)
    (hcfl : speed * timeStep = cellWidth)
    (cellAverage : ℤ → ℝ) (i : ℤ) :
    positiveUpwindStep timeStep cellWidth speed cellAverage i =
      cellAverage (i - 1) := by
  rw [positiveUpwindStep_eq_backward_difference timeStep cellWidth speed cellAverage i hspeed,
    hcfl, div_self hwidth.ne']
  ring

/-- The same unit-CFL upwind step propagates exact translated cell
averages for any initial profile represented by those averages. -/
theorem exactAverages
    (h speed timeStep distance : ℝ) (hh : 0 < h)
    (hspeed : 0 < speed) (hcfl : speed * timeStep = h)
    (profile : ℝ → Fin 1 → ℝ) (i : ℤ) :
    positiveUpwindStep timeStep h speed
      (fun j => CFLUnitShift.averaged h hh profile distance j 0) i =
      CFLUnitShift.averaged h hh profile
        (distance + speed * timeStep) i 0 := by
  rw [godunovUnitCFLUnitShift speed timeStep h hspeed hh hcfl,
    hcfl, CFLUnitShift.averaged_eq_shift]

/-- 's exact-average statement for a locally integrable physical
profile on a positive forward-time mesh. The physical average interpretation is
provided by `CFLUnitShift.averaged_is_cell_average`; the shift identity reuses
`exactAverages`. -/
theorem exactAverages_integrable
    (h speed timeStep distance : ℝ) (hh : 0 < h)
    (hspeed : 0 < speed) (_htime : 0 < timeStep)
    (hcfl : speed * timeStep = h) (profile : ℝ → Fin 1 → ℝ)
    (_hintegrable : ∀ a b, IntervalIntegrable profile MeasureTheory.volume a b)
    (i : ℤ) :
    positiveUpwindStep timeStep h speed
      (fun j => CFLUnitShift.averaged h hh profile distance j 0) i =
      CFLUnitShift.averaged h hh profile (distance + speed * timeStep) i 0 :=
  exactAverages h speed timeStep distance hh hspeed hcfl profile i

end NumStability

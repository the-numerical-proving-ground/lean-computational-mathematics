/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.ModifiedUpwind
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.Examples.CFLUnitShift
import Mathlib.Tactic.Ring

/-!
# Exact integer-cell shifts

At Courant numbers one and two, the modified three-cell method
selects the cell average one or two cells to the left. Translation of a
profile by the same integer number of cell widths gives those averages.
-/

namespace NumStability

/-- At Courant number one, selects the immediately left cell. -/
theorem unitShift
    (speed timeStep cellWidth priorLeft left current : ℝ)
    (hspeed : 0 < speed) (hwidth : 0 < cellWidth)
    (hcfl : speed * timeStep = cellWidth) :
    modifiedUpwindStep speed timeStep cellWidth
      priorLeft left current = left := by
  rw [modifiedUpwind speed timeStep cellWidth priorLeft left current
    hspeed hwidth.ne', hcfl, div_self hwidth.ne']
  ring

/-- At Courant number two, selects the cell two places left. -/
theorem twoShift
    (speed timeStep cellWidth priorLeft left current : ℝ)
    (hspeed : 0 < speed) (hwidth : 0 < cellWidth)
    (hcfl : speed * timeStep = 2 * cellWidth) :
    modifiedUpwindStep speed timeStep cellWidth
      priorLeft left current = priorLeft := by
  rw [modifiedUpwind speed timeStep cellWidth priorLeft left current
    hspeed hwidth.ne', hcfl]
  rw [mul_div_cancel_right₀ _ hwidth.ne']
  ring

/-- Translating a profile by two cell widths shifts its exact cell
averages two integer cells, by two applications of the existing theorem. -/
theorem averaged_twoShift
    {ι : Type*} [Fintype ι] (h : ℝ) (hh : 0 < h)
    (profile : ℝ → ι → ℝ) (distance : ℝ) (i : ℤ) :
    CFLUnitShift.averaged h hh profile (distance + 2 * h) i =
      CFLUnitShift.averaged h hh profile distance (i - 2) := by
  have ht : distance + 2 * h = (distance + h) + h := by ring
  rw [ht, CFLUnitShift.averaged_eq_shift,
    CFLUnitShift.averaged_eq_shift]
  congr 1
  ring

/-- Courant one: applying to exact initial
cell averages gives the exact advected cell average after one step. -/
theorem unitExact
    (h speed timeStep distance : ℝ) (hh : 0 < h)
    (hspeed : 0 < speed) (hcfl : speed * timeStep = h)
    (profile : ℝ → Fin 1 → ℝ) (i : ℤ) :
    modifiedUpwindStep speed timeStep h
        (CFLUnitShift.averaged h hh profile distance (i - 2) 0)
        (CFLUnitShift.averaged h hh profile distance (i - 1) 0)
        (CFLUnitShift.averaged h hh profile distance i 0) =
      CFLUnitShift.averaged h hh profile
        (distance + speed * timeStep) i 0 := by
  rw [unitShift speed timeStep h _ _ _ hspeed hh hcfl,
    hcfl, CFLUnitShift.averaged_eq_shift]

/-- Courant two: the same method advances exact cell
averages by two cells at the corresponding physical transport distance. -/
theorem twoExact
    (h speed timeStep distance : ℝ) (hh : 0 < h)
    (hspeed : 0 < speed) (hcfl : speed * timeStep = 2 * h)
    (profile : ℝ → Fin 1 → ℝ) (i : ℤ) :
    modifiedUpwindStep speed timeStep h
        (CFLUnitShift.averaged h hh profile distance (i - 2) 0)
        (CFLUnitShift.averaged h hh profile distance (i - 1) 0)
        (CFLUnitShift.averaged h hh profile distance i 0) =
      CFLUnitShift.averaged h hh profile
        (distance + speed * timeStep) i 0 := by
  rw [twoShift speed timeStep h _ _ _ hspeed hh hcfl,
    hcfl, averaged_twoShift]

/-- at either listed integer Courant number, the modified
upwind method advances the cell averages of any locally integrable physical
profile exactly on a positive forward-time mesh. -/
theorem integerCourantExact_integrable
    (h speed timeStep distance : ℝ) (hh : 0 < h)
    (hspeed : 0 < speed) (_htime : 0 < timeStep) (profile : ℝ → Fin 1 → ℝ)
    (_hintegrable : ∀ a b, IntervalIntegrable profile MeasureTheory.volume a b)
    (i : ℤ) (hcfl : speed * timeStep = h ∨ speed * timeStep = 2 * h) :
    modifiedUpwindStep speed timeStep h
      (CFLUnitShift.averaged h hh profile distance (i - 2) 0)
      (CFLUnitShift.averaged h hh profile distance (i - 1) 0)
      (CFLUnitShift.averaged h hh profile distance i 0) =
      CFLUnitShift.averaged h hh profile (distance + speed * timeStep) i 0 := by
  rcases hcfl with hunit | htwo
  · exact unitExact h speed timeStep distance hh hspeed hunit profile i
  · exact twoExact h speed timeStep distance hh hspeed htwo profile i

end NumStability

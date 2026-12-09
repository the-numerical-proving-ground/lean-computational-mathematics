/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.ConservativeUpdate
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.IntegerLocalNumericalFlux

/-!
# Local Numerical Flux

An interface flux is computed from the two adjacent cell averages. Substituting
that choice into the conservative update produces the three-point formula.
-/

namespace NumStability

/-- one shared interface flux depends only on its adjacent
cell averages. -/
theorem localInterfaceFlux_eq_two_state_flux {m : ℕ}
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (cellAverage : ℤ → (Fin m → ℝ)) (i : ℤ) :
    localInterfaceFlux numericalFlux cellAverage i =
      numericalFlux (cellAverage (i - 1)) (cellAverage i) := rfl

/-- the local numerical-flux choice yields the conservative
three-point update, with right flux minus left flux. -/
theorem finiteVolumeUpdate_eq_adjacent_flux_difference {m : ℕ}
    (timeStep cellWidth : ℝ)
    (numericalFlux : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (cellAverage : ℤ → (Fin m → ℝ)) (i : ℤ) :
    finiteVolumeUpdate timeStep cellWidth cellAverage
        (localInterfaceFlux numericalFlux cellAverage) i =
      cellAverage i - (timeStep / cellWidth) •
        (numericalFlux (cellAverage i) (cellAverage (i + 1)) -
          numericalFlux (cellAverage (i - 1)) (cellAverage i)) := by
  simp [finiteVolumeUpdate, conservativeFluxDifferenceUpdateInt,
    localInterfaceFlux]

end NumStability

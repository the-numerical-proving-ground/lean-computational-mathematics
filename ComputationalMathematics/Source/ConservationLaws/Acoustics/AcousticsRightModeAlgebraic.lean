/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics
import ComputationalMathematics.Source.ConservationLaws.Advection.OneWayWave
import Mathlib.Analysis.Real.Sqrt

/-!
# Right acoustic mode on the positive-ratio domain



The real coordinate and partial-derivative context is on.

This separate algebraic-domain statement uses exactly the positive-ratio
condition for `sqrt (K / ρ) > 0`. It asserts the characteristic equation for
the actual pressure and velocity of a given classical acoustic system. It
does not assert physical admissibility of negative material parameters.
-/

namespace NumStability

/-- The given acoustic system's right invariant `p + ρ c u`, with
`c = sqrt (K / ρ)`, obeys the positive-speed one-way equation whenever
`K / ρ > 0`. Nonzero density is supplied by the acoustic-system certificate. -/
theorem acousticsRightMode_of_pos_ratio
    {bulkModulus density : ℝ}
    (system : LinearAcousticsSolution bulkModulus density)
    (hratio : 0 < bulkModulus / density) :
    0 < Real.sqrt (bulkModulus / density) ∧
      ∀ x t,
        oneWayWaveAt
          (linearAcousticsRightInvariant system.pressure system.velocity
            density (Real.sqrt (bulkModulus / density)))
          (Real.sqrt (bulkModulus / density)) x t := by
  have hmaterial : bulkModulus =
      density * (Real.sqrt (bulkModulus / density)) ^ 2 := by
    rw [Real.sq_sqrt hratio.le]
    field_simp [system.density_ne_zero]
  refine ⟨Real.sqrt_pos.2 hratio, ?_⟩
  intro x t
  exact linearAcousticsRightInvariant_isLinearAdvectionSolutionAt
    system.pressure system.velocity bulkModulus density
    (Real.sqrt (bulkModulus / density)) x t system.density_ne_zero
    hmaterial (system.satisfies x t)

end NumStability

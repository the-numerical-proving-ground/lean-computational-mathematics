/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.PressureSoundSpeedTarget

/-!
# Sound speed from the pressure-law derivative
-/

namespace NumStability.ConservationLaws

/-- reusing the audited bulk-modulus producer. -/
theorem pressureSoundSpeed : pressureSoundSpeedTarget := by
  intro pressureLaw densityBackground pressureSlope soundSpeed
    hdensity _ hpressure hsoundSpeed
  rw [bulkModulus pressureLaw densityBackground pressureSlope hdensity hpressure] at hsoundSpeed
  convert hsoundSpeed using 1
  field_simp [ne_of_gt hdensity]

end NumStability.ConservationLaws

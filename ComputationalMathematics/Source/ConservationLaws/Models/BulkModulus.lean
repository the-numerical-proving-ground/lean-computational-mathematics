/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.BulkModulusTarget

/-!
# Bulk Modulus
-/

namespace NumStability.ConservationLaws

/-- The acoustic bulk-modulus identity. -/
theorem bulkModulus : bulkModulusTarget := by
  intro pressureLaw densityBackground pressureSlope _hdensity hpressure
  simp [acousticBulkModulus, hpressure.deriv]

end NumStability.ConservationLaws

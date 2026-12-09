/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics
import ComputationalMathematics.Source.ConservationLaws.Acoustics.BulkModulusModel

/-!
# Stationary-background acoustics matrix
-/

namespace NumStability.ConservationLaws

/-- The result is the zero-background-velocity specialization of the
convected pressure--velocity matrix, with the bulk modulus from the relation. -/
def stationaryAcousticsMatrixTarget : Prop :=
  ∀ (pressureLaw : ℝ → ℝ) (densityBackground pressureSlope : ℝ),
    0 < densityBackground → 0 < pressureSlope →
      HasDerivAt pressureLaw pressureSlope densityBackground →
        convectedLinearAcousticsMatrix
            (acousticBulkModulus pressureLaw densityBackground) densityBackground 0 =
          linearAcousticsMatrix
            (acousticBulkModulus pressureLaw densityBackground) densityBackground

end NumStability.ConservationLaws

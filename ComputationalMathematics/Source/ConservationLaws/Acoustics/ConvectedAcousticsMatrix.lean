/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.ConvectedAcousticsMatrixTarget

/-!
# Matrix form of convected linear acoustics
-/

namespace NumStability.ConservationLaws

/-- the pressure--velocity are equivalent to
their displayed two-component constant-matrix system. -/
theorem convectedAcousticsMatrix : convectedAcousticsMatrixTarget := by
  intro pressureLaw pressure velocity pressureSlope densityBackground backgroundVelocity x t
    hdensity _
  exact convectedLinearAcoustics_matrixForm_iff pressure velocity
    (acousticBulkModulus pressureLaw densityBackground)
    densityBackground backgroundVelocity x t (ne_of_gt hdensity)

end NumStability.ConservationLaws

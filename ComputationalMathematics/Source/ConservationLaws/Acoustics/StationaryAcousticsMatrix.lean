/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.StationaryAcousticsMatrixTarget

/-!
# Stationary-background acoustics matrix
-/

namespace NumStability.ConservationLaws

/-- setting the background velocity to zero gives
the standard stationary pressure--velocity acoustics matrix. -/
theorem stationaryAcousticsMatrix : stationaryAcousticsMatrixTarget := by
  intro pressureLaw densityBackground pressureSlope _ _ _
  rfl

end NumStability.ConservationLaws

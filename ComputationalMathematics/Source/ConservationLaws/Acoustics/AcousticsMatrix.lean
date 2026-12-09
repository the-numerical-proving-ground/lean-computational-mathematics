/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticsMatrixTarget
import ComputationalMathematics.Source.ConservationLaws.FluidModels.FluidJacobian

/-!
# The constant acoustics matrix
-/

namespace NumStability.ConservationLaws

/-- Evaluating the gas-flux Jacobian at the background gives. -/
theorem acousticsMatrix : acousticsMatrixTarget := by
  intro pressureLaw densityBackground velocityBackground pressureSlope hdensity hpressure
  obtain ⟨hphysical, derivative, hderivative, hmatrix⟩ :=
    fluidJacobian pressureLaw densityBackground velocityBackground pressureSlope hdensity hpressure
  exact ⟨derivative, hderivative, hmatrix.trans hphysical⟩

end NumStability.ConservationLaws

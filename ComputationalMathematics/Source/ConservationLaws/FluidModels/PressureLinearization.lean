/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.PressureExpansion
import ComputationalMathematics.Source.ConservationLaws.FluidModels.PressureLinearizationTarget

/-!
# Pressure perturbation first variation
-/

namespace NumStability.ConservationLaws

/-- The pressure perturbation relation reuses the accepted pressure first
variation rather than asserting a finite-perturbation equality. -/
theorem pressureLinearization : pressureLinearizationTarget := by
  exact pressureExpansion

end NumStability.ConservationLaws

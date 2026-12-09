/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.MaterialDisplacementTarget

/-!
# Planar displacement components
-/

namespace NumStability.ConservationLaws

/-- The displacement from reference to current position is the coordinate difference. -/
theorem materialDisplacementFormula : materialDisplacementTarget := by
  intro X Y x y t
  rfl

end NumStability.ConservationLaws

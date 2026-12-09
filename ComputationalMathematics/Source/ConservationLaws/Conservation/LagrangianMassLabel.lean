/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.LagrangianMassLabelTarget

/-!
# Initial-density particle labels
-/

namespace NumStability.ConservationLaws

/-- The label definition is exactly the oriented initial-density integral. -/
theorem lagrangianMassLabelFormula : lagrangianMassLabelTarget := by
  intro initialDensity referenceLocation x _
  rfl

end NumStability.ConservationLaws

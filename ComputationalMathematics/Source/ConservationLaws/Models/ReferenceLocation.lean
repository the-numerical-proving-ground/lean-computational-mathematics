/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.ReferenceLocationTarget

/-!
# Current material location
-/

namespace NumStability.ConservationLaws

/-- The planar reference-to-current map has the displayed coordinate value. -/
theorem currentMaterialLocationFormula : currentMaterialLocationTarget := by
  intro X Y x y t
  rfl

end NumStability.ConservationLaws

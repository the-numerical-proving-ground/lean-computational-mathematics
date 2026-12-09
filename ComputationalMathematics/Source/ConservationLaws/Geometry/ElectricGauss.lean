/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.ElectricGaussTarget

/-!
# Electric Gauss constraint
-/

namespace NumStability.ConservationLaws

/-- The charge-free divergence constraint is its three diagonal Cartesian
spatial partials, each with an actual derivative witness. -/
theorem electricGauss : electricGaussTarget := by
  intro electricDisplacement position time
  rfl

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.SectionMassUnitsTarget

/-!
# Unit-aware section mass
-/

namespace NumStability.ConservationLaws

/-- The source-facing, unit-aware form of. -/
theorem sectionMassFromLinearDensityFormula : sectionMassFromLinearDensityTarget := by
  intro q x₁ x₂ t _hordered _hintegrable
  rfl

end NumStability.ConservationLaws

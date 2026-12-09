/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.DomainPressureTarget

/-!
# On the model domains

The given pressure law determines pressure by composition with the density
field. Subtype membership supplies exactly the law's evaluation domain.
-/

namespace NumStability.ConservationLaws

/-- The model pressure equals its specified constitutive law at the density. -/
theorem domainPressure : domainPressureTarget := by
  intro densityDomain spaceTimeDomain pressureLaw density location
  rfl

end NumStability.ConservationLaws

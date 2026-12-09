/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerFluxDomainTarget

/-!
# Domain-aware tracer flux
-/

namespace NumStability.ConservationLaws

/-- At every admitted position and time, the signed tracer-mass flux is the
prescribed signed velocity times the nonnegative linear tracer density. -/
theorem domainAwareFluxProduct : domainAwareFluxProductTarget := by
  intro spatialDomain temporalDomain velocity density x t hx ht hdensity
  rfl

end NumStability.ConservationLaws

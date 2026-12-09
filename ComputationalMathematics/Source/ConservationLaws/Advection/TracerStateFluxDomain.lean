/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerStateFluxDomainTarget

/-!
# Domain-aware tracer state flux
-/

namespace NumStability.ConservationLaws

/-- At every admitted position and time, the prescribed-velocity flux function
maps a physical local density state to signed velocity times that state. -/
theorem domainAwareStateFluxProduct : domainAwareStateFluxProductTarget := by
  intro spatialDomain temporalDomain velocity state x t hx ht hstate
  rfl

end NumStability.ConservationLaws

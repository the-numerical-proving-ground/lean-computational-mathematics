/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.IsentropicPressureTarget
import ComputationalMathematics.Source.ConservationLaws.FluidModels.DomainPressure

/-!
# Isentropic Pressure

The special isentropic pressure model evaluates its supplied real-power law
at the positive local density. This is a constitutive identity; slope
positivity and the constant-entropy model are separate source claims.
-/

namespace NumStability.ConservationLaws

/-- The isentropic equation of state is `p = κ̂ * ρ ^ γ` on positive density. -/
theorem isentropicPressure : isentropicPressureTarget := by
  intro coefficient exponent spaceTimeDomain density location
  simpa only [isentropicPressureLaw] using
    (domainPressure (Set.Ioi 0) spaceTimeDomain
      (isentropicPressureLaw coefficient exponent) density location)

end NumStability.ConservationLaws

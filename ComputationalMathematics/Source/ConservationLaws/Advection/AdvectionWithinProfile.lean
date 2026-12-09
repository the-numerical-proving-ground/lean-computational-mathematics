/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.WithinDomains
import ComputationalMathematics.Source.ConservationLaws.Advection.AdvectionWithinProfileTarget

/-!
# The translated advection profile on explicit domains

The source's smooth classical instances are included in the domain-aware
transport theorem. On more general sets the conclusion selects derivative
witnesses satisfying the equation; it does not assert uniqueness of every
possible within-derivative value.
-/

namespace NumStability.ConservationLaws

/-- The audited domain-aware strengthening of the forward assertion in the relation. -/
theorem advectionWithinProfile : advectionWithinProfileTarget := by
  intro profile profileDerivative velocity x t spaceDomain timeDomain profileDomain
    _hx _ht hspace htime hprofile
  simpa only [IsLinearAdvectionSolutionWithinAt, smul_eq_mul] using
    travelingWave_isLinearAdvectionSolutionWithinAt velocity x t
      spaceDomain timeDomain profileDomain hspace htime hprofile

end NumStability.ConservationLaws

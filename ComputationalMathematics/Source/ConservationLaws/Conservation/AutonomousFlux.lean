/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.AutonomousFluxTarget

/-!
# Autonomous scalar fluxes
-/

namespace NumStability.ConservationLaws

/-- A scalar flux is autonomous on selected domains exactly when it has a
state-only representative there. -/
theorem autonomousFluxCharacterization : autonomousFluxTarget := by
  intro stateDomain spatialDomain temporalDomain spaceTimeFlux
  rfl

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.AutonomousMassBalanceRewriteTarget

/-!
# Autonomous Mass Balance Rewrite

The inherited section-mass balance is rewritten using the autonomous flux at
the two endpoints. The target is independent of the chosen realization of
section mass and of the temporal derivative domain.
-/

namespace NumStability.ConservationLaws

/-- Autonomous endpoint substitution rewrites the derivative value in the
section-mass conservation balance. -/
theorem autonomousMassBalanceRewrite : autonomousMassBalanceRewriteTarget := by
  intro q flux leftFlux rightFlux mass a b t timeDomain _hab _ht hleft hright
  rw [hleft, hright]

end NumStability.ConservationLaws

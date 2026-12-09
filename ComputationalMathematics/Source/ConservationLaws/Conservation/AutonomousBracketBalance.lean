/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.AutonomousBracketBalanceTarget

/-!
# Autonomous Bracket Balance

The endpoint bracket is an algebraic rewriting of the autonomous integral
conservation law. This theorem does not supply that law independently.
-/

namespace NumStability.ConservationLaws

/-- Rewrite the mass derivative using the signed endpoint bracket of the relation. -/
theorem autonomousBracketBalance : autonomousBracketBalanceTarget := by
  intro q flux a b t _hab
  simp only [neg_sub]

end NumStability.ConservationLaws

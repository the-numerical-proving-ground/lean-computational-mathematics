/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.VariableVelocityCharacteristicEquationTarget

/-!
# Variable-velocity characteristic equation

The source uses the ordinary derivative along a characteristic. On a time
domain with unique within-domain derivatives, its derivative predicate is
equivalent to the displayed derivative equation. Local existence is handled
separately by `variableVelocityCharacteristicExistence`.
-/

namespace NumStability.ConservationLaws

/-- A supplied differentiable characteristic satisfying the ODE derivative
predicate has the derivative value displayed in. -/
theorem variableVelocityCharacteristicEquation :
    variableVelocityCharacteristicEquationTarget := by
  intro velocity curve initialPoint timeDomain _ hinitial hunique hcurve
  refine ⟨hinitial, ?_⟩
  intro t ht
  exact (hcurve t ht).derivWithin (hunique t ht)

end NumStability.ConservationLaws

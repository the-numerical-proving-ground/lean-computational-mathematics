/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.ConservationLaws.VariableVelocityCharacteristics
import ComputationalMathematics.Source.ConservationLaws.Advection.VariableVelocityCharacteristicTarget

/-!
# The conservative variable-velocity characteristic identity

 follows from the actual chain and product rules on the physical
domain. The independently audited target permits arbitrary real normed values.
-/

namespace NumStability.ConservationLaws

/-- the density rate along a characteristic is minus velocity divergence times density. -/
theorem variableVelocityCharacteristic : variableVelocityCharacteristicTarget := by
  intro E _ _ q velocity curve F velocityDerivative t spaceDomain timeDomain characteristicTimes
    htime hcurveDomain hspaceUnique htimeUnique hF hvelocity hcurve hpde
  exact conservativeTransport_hasDerivWithinAt_characteristic htime hcurveDomain
    hspaceUnique htimeUnique hF hvelocity hcurve hpde

end NumStability.ConservationLaws

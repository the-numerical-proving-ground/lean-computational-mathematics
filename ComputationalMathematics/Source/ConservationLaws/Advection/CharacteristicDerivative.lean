/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.WithinCharacteristics
import ComputationalMathematics.Source.ConservationLaws.Advection.CharacteristicDerivativeTarget

/-!
# Characteristic Derivative

The audited target retains the actual chain rule and advection derivatives on
compatible domains. Its classical scalar specialization is the source claim.
-/

namespace NumStability.ConservationLaws

/-- A characteristic of an advection solution has zero within-derivative. -/
theorem characteristicDerivative : characteristicDerivativeTarget := by
  intro E _ _ field jointDerivative velocity origin t spaceDomain timeDomain
    characteristicTimes htime hcurveDomain hspaceUnique htimeUnique hF hpde
  exact linearAdvection_hasDerivWithinAt_characteristic htime hcurveDomain
    hspaceUnique htimeUnique hF hpde

end NumStability.ConservationLaws

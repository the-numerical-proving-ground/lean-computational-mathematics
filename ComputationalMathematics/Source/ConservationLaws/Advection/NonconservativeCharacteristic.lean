/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.NonconservativeCharacteristics
import ComputationalMathematics.Source.ConservationLaws.Advection.NonconservativeCharacteristicTarget

/-!
# The nonconservative characteristic constancy

The assertion following follows from the actual material derivative
and continuous extension from the interior of each characteristic segment.
-/

namespace NumStability.ConservationLaws

/-- A solution of nonconservative advection stays constant along its particle characteristics. -/
theorem nonconservativeCharacteristic : nonconservativeCharacteristicTarget := by
  intro E _ _ q velocity curve F qt qx a b spaceDomain timeDomain hab hcurveDomain
    hcontinuous hderivatives
  exact nonconservativeTransport_characteristic_eq hab hcurveDomain hcontinuous hderivatives

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitiveJacobianTarget
import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitiveConservativePrimitive
import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitivePrimitiveLinearization

/-!
# Gas Primitive Jacobian
-/

namespace NumStability.ConservationLaws

/-- Smooth conservative Euler balances yield, whose first variation
about a constant positive-density state is the pressure-velocity acoustic
system. -/
theorem gasPrimitiveJacobian : gasPrimitiveJacobianTarget :=
  ⟨conservativePrimitive, primitiveLinearization⟩

end NumStability.ConservationLaws

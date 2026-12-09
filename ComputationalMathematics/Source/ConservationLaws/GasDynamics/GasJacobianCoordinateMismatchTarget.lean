/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitiveJacobianTarget
import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticsMatrixTarget
import ComputationalMathematics.Source.ConservationLaws.Acoustics.ConvectedAcousticsMatrixTarget

/-! The primitive linearization in pressure–velocity coordinates and the
conserved-variable flux Jacobian describe different coordinate representations. -/

namespace NumStability.ConservationLaws

/-- The primitive Jacobian formula together with a witness distinguishing it
from the conserved-variable flux Jacobian. -/
def gasJacobianCoordinateMismatchTarget : Prop :=
  gasPrimitiveJacobianTarget ∧
    fluidFluxJacobian (fluidConservedState 1 0) 2 ≠
      convectedLinearAcousticsMatrix 2 1 0


end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasJacobianCoordinateMismatchTarget
import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitiveJacobian
import Mathlib.Tactic

/-!
# Gas Jacobians in conserved and primitive variables

The conserved-variable flux Jacobian and the pressure–velocity coefficient
matrix differ at a stationary state.
-/

namespace NumStability.ConservationLaws

theorem gasJacobianCoordinateMismatch :
    gasJacobianCoordinateMismatchTarget := by
  constructor
  · exact gasPrimitiveJacobian
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [fluidFluxJacobian, fluidConservedState,
      convectedLinearAcousticsMatrix] at h01


/-- The literal density/momentum matrix differs from the pressure/velocity matrix. -/
theorem conservedAndPrimitiveJacobians_ne :
    fluidFluxJacobian (fluidConservedState 1 0) 2 ≠
      convectedLinearAcousticsMatrix 2 1 0 :=
  gasJacobianCoordinateMismatch.2

/-- The pressure/velocity primitive equations themselves remain valid. -/
theorem correctedPrimitive : gasPrimitiveJacobianTarget :=
  gasJacobianCoordinateMismatch.1

end NumStability.ConservationLaws

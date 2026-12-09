/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitiveConservativePrimitiveTarget
import ComputationalMathematics.Source.ConservationLaws.GasDynamics.GasPrimitivePrimitiveLinearizationTarget

/-!
# Nonlinear primitive equations and their linearization

The source prints for the final pressure-velocity acoustics system.
Its pressure-velocity equations are numbered; is written in
conservative density-momentum variables. The target uses the printed
pressure-velocity equations and records the numbering error separately.
-/

namespace NumStability.ConservationLaws

/-- The two derivations, each with explicit
classical derivative hypotheses and its own state domain. -/
def gasPrimitiveJacobianTarget : Prop :=
  conservativePrimitiveTarget ∧
    primitiveLinearizationTarget

end NumStability.ConservationLaws

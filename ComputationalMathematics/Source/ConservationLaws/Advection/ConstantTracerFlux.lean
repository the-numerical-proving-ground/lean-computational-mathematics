/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.ConstantTracerFluxTarget

/-!
# Constant-velocity tracer flux

 specializes the state flux to constant velocity. Substitution
in the existing product convention removes the position and time arguments.
-/

namespace NumStability.ConservationLaws

/-- The constant-velocity specialization of the state flux. -/
theorem constantTracerFluxDefinition : constantTracerFluxTarget := by
  intro velocity state x t
  rfl

end NumStability.ConservationLaws

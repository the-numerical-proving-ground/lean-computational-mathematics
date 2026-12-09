/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.VariableLinearTarget

/-!
# Variable-coefficient linear system
-/

namespace NumStability.ConservationLaws

/-- The integrated variable-linear equation has precisely the displayed
classical solution relation, with coefficient dependent on space only. -/
theorem linearSystemVariableLinear : variableLinearTarget := by
  intro ι _ coefficient q x t
  simp [FirstOrderEquation.IsClassicalSolutionAt,
    FirstOrderEquation.variableLinear, FirstOrderEquation.residual]

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.QuasilinearTarget

/-!
# Quasilinear system
-/

namespace NumStability.ConservationLaws

/-- The generic first-order equation object realizes the displayed
quasilinear residual and its pointwise hyperbolicity criterion. -/
theorem triangularQuasilinear : quasilinearTarget := by
  intro ι _ coefficient state x t
  constructor
  · rfl
  · intro q
    simp [quasilinearTargetSystem, FirstOrderEquation.IsClassicalSolutionAt,
      FirstOrderEquation.residual]

end NumStability.ConservationLaws

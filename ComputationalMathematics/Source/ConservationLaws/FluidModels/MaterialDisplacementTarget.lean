/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.MaterialDisplacementModel

/-!
# Displacement components
-/

namespace NumStability.ConservationLaws

/-- The displacement components are the current coordinates minus the reference coordinates. -/
def materialDisplacementTarget : Prop :=
  ∀ (X Y : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ),
    materialDisplacement X Y x y t = (X x y t - x, Y x y t - y)

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ConservativeVariableLinearTarget

/-!
# Conservative variable-coefficient system
-/

namespace NumStability.ConservationLaws

/-- The spatially dependent linear flux has exactly the displayed classical
conservation equation. -/
theorem conservativeVariableLinear :
    conservativeVariableLinearTarget := by
  intro ι _ coefficient
  refine ⟨fun x state => (coefficient x).mulVec state, ?_, ?_⟩
  · intro x state
    rfl
  · intro q x t
    rfl

end NumStability.ConservationLaws

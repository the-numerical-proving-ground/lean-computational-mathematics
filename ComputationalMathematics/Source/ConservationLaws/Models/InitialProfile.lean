/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.InitialProfileTarget

/-!
# The prescribed initial profile

 identifies the initial-time slice with the prescribed profile.
Function extensionality gives the pointwise form of this condition.
-/

namespace NumStability.ConservationLaws

/-- Function equality and the pointwise initial-data condition in the relation agree. -/
theorem initialProfileDefinition : initialProfileTarget := by
  intro field initial initialTime
  exact funext_iff

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.TravelingProfileTarget

/-!
# Vector travelling-wave ansatz
-/

namespace NumStability.ConservationLaws

/-- The source's vector travelling-wave ansatz reuses the canonical translated
profile constructor. -/
theorem travelingProfile : travelingProfileTarget := by
  intro m _ profile speed x t _
  rfl

end NumStability.ConservationLaws

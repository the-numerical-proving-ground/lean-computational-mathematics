/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticStateTarget

/-!
# Pressure--velocity acoustic state notation
-/

namespace NumStability.ConservationLaws

/-- The source's acoustic state notation reuses the canonical pressure--velocity
state in the stated component order. -/
theorem acousticState : acousticStateTarget := by
  intro pressure velocity x t
  rfl

end NumStability.ConservationLaws

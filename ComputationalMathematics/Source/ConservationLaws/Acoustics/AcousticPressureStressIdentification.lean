/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticPressureStressIdentificationTarget

/-!
# The pressure/stress sign convention
-/

namespace NumStability.ConservationLaws

/-- The acoustic pressure identified with normal elastic stress has the
opposite sign, including the compressive-stress sign criterion. -/
theorem acousticPressureStressIdentification :
    acousticPressureStressIdentificationTarget := by
  intro normalStress x t
  simp [acousticPressureFromNormalStress]

end NumStability.ConservationLaws

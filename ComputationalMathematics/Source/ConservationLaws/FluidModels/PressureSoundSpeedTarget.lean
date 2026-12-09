/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.BulkModulus

/-!
# Sound speed from the pressure-law derivative
-/

namespace NumStability.ConservationLaws

/-- obtained by substituting the bulk-modulus identity
into the sound-speed formula. -/
def pressureSoundSpeedTarget : Prop :=
  ∀ (pressureLaw : ℝ → ℝ)
      (densityBackground pressureSlope soundSpeed : ℝ),
    0 < densityBackground → 0 < pressureSlope →
      HasDerivAt pressureLaw pressureSlope densityBackground →
        soundSpeed = Real.sqrt
          (acousticBulkModulus pressureLaw densityBackground /
            densityBackground) →
          soundSpeed = Real.sqrt pressureSlope

end NumStability.ConservationLaws

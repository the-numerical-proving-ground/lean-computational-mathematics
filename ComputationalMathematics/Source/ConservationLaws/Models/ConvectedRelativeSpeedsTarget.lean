/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.ConvectedAcousticsEigenvaluesTarget

/-!
# ConvectedRelativeSpeedsTarget

Target for observer-relative acoustic characteristic speeds.
-/

namespace NumStability.ConservationLaws

/-- Observer-relative characteristic speeds of convected acoustics. -/
def convectedRelativeSpeedsTarget : Prop :=
  ∀ (bulkModulus density backgroundVelocity : ℝ),
    0 < bulkModulus → 0 < density →
      let soundSpeed := Real.sqrt (bulkModulus / density)
      Module.End.HasEigenvalue
        (Matrix.toLin' (convectedLinearAcousticsMatrix
          bulkModulus density backgroundVelocity))
        (backgroundVelocity - soundSpeed) ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (convectedLinearAcousticsMatrix
          bulkModulus density backgroundVelocity))
        (backgroundVelocity + soundSpeed) ∧
      (backgroundVelocity - soundSpeed) - backgroundVelocity = -soundSpeed ∧
      (backgroundVelocity + soundSpeed) - backgroundVelocity = soundSpeed


end NumStability.ConservationLaws

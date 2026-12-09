/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.ScalarAdvection
import ComputationalMathematics.Source.ConservationLaws.Advection.OneWayWave

/-!
# Advection and one-way-wave identity



-/

namespace NumStability

/-- After renaming the unknown and the constant speed, and
The stated relation have exactly the same pointwise mathematical specification. -/
theorem advectionWaveIdentity
    (field : ℝ → ℝ → ℝ) (speed x t : ℝ) (_hspeed : 0 < speed) :
    scalarAdvectionAt field speed x t ↔
      oneWayWaveAt field speed x t :=
  Iff.rfl

end NumStability

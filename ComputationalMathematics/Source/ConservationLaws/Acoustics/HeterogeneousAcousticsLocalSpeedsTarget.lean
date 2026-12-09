/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.StationaryAcousticsEigenvaluesTarget

/-!
# HeterogeneousAcousticsLocalSpeedsTarget

Target for pointwise heterogeneous-acoustic characteristic speeds.
-/

namespace NumStability.ConservationLaws

/-- Pointwise acoustic characteristic speeds in a heterogeneous medium. -/
def heterogeneousAcousticsLocalSpeedsTarget : Prop :=
  ∀ (bulkModulus density : ℝ → ℝ) (x : ℝ),
    0 < bulkModulus x → 0 < density x →
      let soundSpeed := Real.sqrt (bulkModulus x / density x)
      Module.End.HasEigenvalue
        (Matrix.toLin' (linearAcousticsMatrix (bulkModulus x) (density x)))
        (-soundSpeed) ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (linearAcousticsMatrix (bulkModulus x) (density x)))
        soundSpeed


end NumStability.ConservationLaws

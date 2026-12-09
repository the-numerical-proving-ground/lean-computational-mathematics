/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.HeterogeneousAcousticsLocalSpeedsTarget
import ComputationalMathematics.Source.ConservationLaws.Acoustics.StationaryAcousticsEigenvalues

/-!
# HeterogeneousAcousticsLocalSpeeds

Proof of pointwise characteristic speeds for heterogeneous acoustics.
-/

namespace NumStability.ConservationLaws

theorem heterogeneousAcousticsLocalSpeeds :
    heterogeneousAcousticsLocalSpeedsTarget := by
  intro bulkModulus density x hbulk hdensity
  exact stationaryAcousticsEigenvalues (bulkModulus x) (density x) hbulk hdensity


end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.FiniteVolume

/-! Integration checks for conservative finite-volume cell and flux relations. -/

namespace NumStabilityTest.FiniteVolumeModels

open NumStability.FiniteVolume.DiscreteModels

example : localConservativityTarget := localConservativity
example : cellUnknownsTarget := cellUnknowns
example : conservativeExchangeTarget := conservativeExchange

end NumStabilityTest.FiniteVolumeModels

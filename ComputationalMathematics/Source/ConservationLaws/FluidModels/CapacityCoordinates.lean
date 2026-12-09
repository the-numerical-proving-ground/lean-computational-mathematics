/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.CapacityCoordinatesTarget

/-!
# CapacityCoordinates

Coordinate identities for a tracer balance with spatial capacity.
-/

namespace NumStability.ConservationLaws

theorem capacityModel : capacityModelTarget := by
  intro capacity state flux
  constructor <;> rfl

#print axioms capacityModel


end NumStability.ConservationLaws

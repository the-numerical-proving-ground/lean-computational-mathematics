/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.ConstantSystemTarget

/-!
# Constant System

The existing constant-linear-flux theorem identifies the actual conservation
equation with the constant-coefficient system. This source wrapper adds no
matrix differentiation or conservation-law producer.
-/

namespace NumStability.ConservationLaws

/-- The given constant matrix defines the source linear conservation system. -/
theorem constantSystem : constantSystemTarget := by
  intro m q coefficient x t qx hqx
  exact conservationLaw_constantLinearFlux_iff q coefficient x t qx hqx

end NumStability.ConservationLaws

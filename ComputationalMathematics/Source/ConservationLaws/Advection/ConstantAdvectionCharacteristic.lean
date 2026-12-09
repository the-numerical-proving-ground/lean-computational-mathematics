/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.ConstantAdvectionCharacteristicTarget

/-!
# ConstantAdvectionCharacteristic

Characteristic propagation for a constant-velocity advection field.
-/

namespace NumStability.ConservationLaws

/-- Constancy of a classical advection field along every straight characteristic. -/
theorem constantAdvectionCharacteristic : constantAdvectionCharacteristicTarget := by
  intro q velocity hdiff hpde origin time
  rw [NumStability.linearAdvection_eq_travelingWave_of_differentiable hdiff hpde]
  simp [NumStability.travelingWave]


end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.NonlinearPWaveSystemTarget
import ComputationalMathematics.Source.ConservationLaws.Models.LongitudinalMotionSystem

/-!
# Nonlinear P-wave equations of motion
-/

namespace NumStability.ConservationLaws

/-- The longitudinal motion equations remain valid when normal stress is an
arbitrary constitutive function of the extensional strain. -/
theorem nonlinearPWaveSystem : nonlinearPWaveSystemTarget := by
  intro X stressLaw density x t Xxt Xtx velocityTime stressSpace
    hdensity hspatial htemporal hvelocityNeighborhood _
    hspaceTime htimeSpace hcomm hvelocityTime hstressSpace hNewton
  exact longitudinalMotionSystem X (nonlinearPWaveStress stressLaw X)
    density x t Xxt Xtx velocityTime stressSpace hdensity
    hspatial htemporal hvelocityNeighborhood hspaceTime htimeSpace hcomm
    hvelocityTime hstressSpace hNewton

end NumStability.ConservationLaws

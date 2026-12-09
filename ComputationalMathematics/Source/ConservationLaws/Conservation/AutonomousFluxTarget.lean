/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.AutonomousFluxModel

/-!
# Proof-free target for the autonomous-flux definition
-/

namespace NumStability.ConservationLaws

/-- Autonomous flux is exactly representability by a state-only function. -/
def autonomousFluxTarget : Prop :=
  ∀ (stateDomain spatialDomain temporalDomain : Set ℝ)
    (spaceTimeFlux : ℝ → ℝ → ℝ → ℝ),
    IsAutonomousFluxOn stateDomain spatialDomain temporalDomain spaceTimeFlux ↔
      ∃ flux : ℝ → ℝ,
        ∀ state ∈ stateDomain, ∀ x ∈ spatialDomain, ∀ t ∈ temporalDomain,
          spaceTimeFlux state x t = flux state

end NumStability.ConservationLaws

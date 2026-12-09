/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.CapacityModel

/-!
# Capacity coordinate definition correspondence

Proof-free target for the conserved-coordinate and flux roles in.
-/

namespace NumStability.ConservationLaws

/-- Capacity weights the conserved coordinate while flux uses the unweighted state. -/
def capacityModelTarget : Prop :=
  ∀ (capacity state : ℝ) (flux : ℝ → ℝ),
    (capacityStateFlux capacity state flux).1 = capacity * state ∧
    (capacityStateFlux capacity state flux).2 = flux state

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.CumulativeSectionConservationModel

/-!
# Cumulative proof-free target for

The finite-time conservation premise contains no derivative conclusion. The
target differentiates accumulated signed endpoint transport to obtain the
instantaneous fixed-section balance.
-/

namespace NumStability.ConservationLaws

/-- Cumulative endpoint-only mass change implies the differential balance. -/
def integralMassBalanceCumulativeTarget : Prop :=
  ∀ (q : ℝ → ℝ → ℝ) (leftFlux rightFlux : ℝ → ℝ) (a b t : ℝ),
    IsCumulativeSectionConservation q leftFlux rightFlux a b t →
    IsSectionMassConservationAt q leftFlux rightFlux a b t

end NumStability.ConservationLaws

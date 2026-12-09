/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.SectionMassBalanceWithProductionModel

/-!
# Revised proof-free target for

The premise distinguishes endpoint transport from net production within the
fixed section. When the internal-production rate vanishes, the actual mass
derivative is exactly the left signed flux minus the right signed flux.
-/

namespace NumStability.ConservationLaws

/-- No internal creation or destruction reduces the section balance to the relation. -/
def integralMassBalanceProductionTarget : Prop :=
  ∀ (q : ℝ → ℝ → ℝ) (leftFlux rightFlux : ℝ → ℝ)
    (internalProduction a b t : ℝ),
    IsSectionMassBalanceWithProductionAt q leftFlux rightFlux
      internalProduction a b t →
    internalProduction = 0 →
    IsSectionMassConservationAt q leftFlux rightFlux a b t

end NumStability.ConservationLaws

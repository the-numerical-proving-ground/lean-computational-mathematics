/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.CombinedAdvectionDiffusionFluxModel

/-!
# Combined advection-diffusion flux target

Proof-free target for the combined-flux definition preceding.
-/

namespace NumStability.ConservationLaws

/-- Simultaneous constant advection and Fick diffusion have flux
`velocity * state - coefficient * gradient`. -/
def combinedAdvectionDiffusionFluxTarget : Prop :=
  ∀ velocity coefficient state gradient : ℝ,
    combinedAdvectionDiffusionFlux velocity coefficient state gradient =
      velocity * state - coefficient * gradient

end NumStability.ConservationLaws

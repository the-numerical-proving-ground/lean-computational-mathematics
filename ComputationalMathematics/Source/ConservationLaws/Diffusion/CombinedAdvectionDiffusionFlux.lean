/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.CombinedAdvectionDiffusionFluxTarget

/-!
# The combined advection-diffusion flux
-/

namespace NumStability.ConservationLaws

/-- The integrated advective and diffusive producers combine to the flux stated
immediately before. -/
theorem combinedAdvectionDiffusionFluxFormula :
    combinedAdvectionDiffusionFluxTarget := by
  intro velocity coefficient state gradient
  simp [combinedAdvectionDiffusionFlux, stateFlux, fickFlux, sub_eq_add_neg]

end NumStability.ConservationLaws

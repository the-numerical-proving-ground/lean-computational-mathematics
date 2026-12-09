/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.FluidFirstVariationTarget
import ComputationalMathematics.Source.ConservationLaws.Models.FirstVariation

/-!
# Linearized fluid equation at a constant background
-/

namespace NumStability.ConservationLaws

/-- The first variation gives the fixed-background system in. -/
theorem fluidFirstVariation : fluidFirstVariationTarget := by
  intro admissibleStates densityBackground velocityBackground _hDensity hBackground
    flux derivative perturbation x t qx hflux hqx
  exact (firstVariation 2 admissibleStates
    ⟨fluidConservedState densityBackground velocityBackground, hBackground⟩
    flux derivative perturbation x t qx hflux hqx).2

end NumStability.ConservationLaws

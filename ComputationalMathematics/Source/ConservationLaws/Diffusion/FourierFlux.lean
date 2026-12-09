/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FourierFluxTarget

/-!
# Fourier heat-flux formula

The Fourier constitutive model evaluates to negative thermal conductivity
times temperature gradient, with physical roles documented in FourierFluxModel.
-/

namespace NumStability.ConservationLaws

/-- The Fourier flux model has the defining value displayed in. -/
theorem fourierHeatFluxFormula : fourierHeatFluxTarget := by
  intro conductivity temperatureGradient
  rfl

end NumStability.ConservationLaws

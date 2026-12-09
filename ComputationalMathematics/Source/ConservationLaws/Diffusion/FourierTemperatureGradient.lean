/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FourierFlux
import ComputationalMathematics.Source.ConservationLaws.Diffusion.FourierTemperatureGradientTarget
import ComputationalMathematics.Source.ConservationLaws.Diffusion.HeatEnergy

/-!
# Fourier energy flux from the temperature gradient

This wrapper connects the constitutive formula to the actual spatial
temperature derivative and reuses the integrated energy and flux formulas.
-/

namespace NumStability.ConservationLaws

/-- The conserved energy density and its Fourier flux use different fields:
the flux input is the temperature gradient. -/
theorem fourierTemperatureGradient : fourierTemperatureGradientTarget := by
  intro temperature capacity conductivity x t gradient hgradient
  refine ⟨thermalEnergy capacity temperature x t, ?_⟩
  rw [hgradient.deriv]
  exact fourierHeatFluxFormula (conductivity x) gradient

end NumStability.ConservationLaws

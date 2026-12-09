/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FourierFluxModel
import ComputationalMathematics.Source.ConservationLaws.Diffusion.HeatEnergyModel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Proof-free target for Fourier flux of an actual temperature gradient

The conserved density is heat capacity times temperature. The Fourier energy
flux uses the temperature gradient, even when that density has a different
spatial derivative.
-/

namespace NumStability.ConservationLaws

/-- Internal energy and Fourier flux at an actual one-dimensional temperature
gradient in. -/
def fourierTemperatureGradientTarget : Prop :=
  ∀ (temperature : ℝ → ℝ → ℝ) (capacity conductivity : ℝ → ℝ)
    (x t gradient : ℝ),
    HasDerivAt (fun ξ => temperature ξ t) gradient x →
      thermalEnergyDensity capacity temperature x t =
          capacity x * temperature x t ∧
        fourierHeatFlux (conductivity x) (deriv (fun ξ => temperature ξ t) x) =
          -(conductivity x * gradient)

end NumStability.ConservationLaws

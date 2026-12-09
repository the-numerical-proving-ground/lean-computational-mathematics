/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FickFluxDensityGradient

/-!
# Physical flux for the diffusion equation

The text reuses the constitutive flux, now evaluating the
diffusion coefficient at the spatial point where the gradient is taken.
-/

namespace NumStability

/-- At a spatial point, the diffusion flux is negative diffusivity times the
actual density gradient. This is the use of 's Fick law. -/
theorem diffusionPhysicalFlux
    (q : ℝ → ℝ → ℝ) (diffusivity : ℝ → ℝ)
    (x t gradient : ℝ)
    (hgradient : HasDerivAt (fun ξ => q ξ t) gradient x) :
    ConservationLaws.fickFlux (diffusivity x)
      (deriv (fun ξ => q ξ t) x) =
        -(diffusivity x * gradient) := by
  exact ConservationLaws.fickFluxDensityGradient
    q (diffusivity x) x t gradient hgradient

end NumStability

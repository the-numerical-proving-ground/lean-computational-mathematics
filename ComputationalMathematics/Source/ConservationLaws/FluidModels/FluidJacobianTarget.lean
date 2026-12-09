/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.FluidJacobianModel

/-!
# The actual gas-flux Jacobian

The target requires an actual Frechet derivative and identifies its matrix in
conserved and physical coordinates. Pressure derivatives are explicit witnesses.
-/

namespace NumStability.ConservationLaws

/--  identifies the actual derivative and its physical-coordinate matrix. -/
def fluidJacobianTarget : Prop :=
  ∀ (pressureLaw : ℝ → ℝ) (density velocity pressureSlope : ℝ), 0 < density →
    HasDerivAt pressureLaw pressureSlope density →
    fluidFluxJacobian (fluidConservedState density velocity) pressureSlope =
      !![0, 1; -velocity ^ 2 + pressureSlope, 2 * velocity] ∧
    ∃ derivative : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      HasFDerivAt (fluidStateFlux pressureLaw) derivative (fluidConservedState density velocity) ∧
      LinearMap.toMatrix' derivative.toLinearMap =
        fluidFluxJacobian (fluidConservedState density velocity) pressureSlope

end NumStability.ConservationLaws

/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.FluxVectorSplitting
import ComputationalMathematics.Source.ConservationLaws.TimeStepping.FluxDifferenceSplitting

/-!
# Flux-vector splitting induces flux-difference splitting

The directional differences in the relation satisfy the flux-jump identity
. The numerical flux recovered through is the original
flux-vector split, including for a nonlinear physical flux whose
values have a positive/negative splitting at each cell state.
-/

namespace NumStability

/-- The induced directional fluctuations split the physical-flux jump
and reproduce exactly the split numerical face flux. -/
theorem vectorDifferenceEquivalence
    {m : ℕ} (physical positive negative : ℤ → (Fin m → ℝ))
    (hsplit : ∀ i, physical i = positive i + negative i) :
    FluxDifferenceSplitting.IsSplit physical
        (FluxVectorSplitting.negativeFluctuation negative)
        (FluxVectorSplitting.positiveFluctuation positive) ∧
      ∀ i, FluxDifferenceSplitting.faceFlux physical
          (FluxVectorSplitting.positiveFluctuation positive) i =
        FluxVectorSplitting.faceFlux positive negative i := by
  constructor
  · intro i
    exact fluxVectorSplitting physical positive negative hsplit i
  · intro i
    exact (splitVectorFlux_eq_physical_flux_offsets physical positive negative hsplit i).1.symm

end NumStability

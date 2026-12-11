import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianLipschitzPsiTwoBound.Signature
import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianConcentration.Contract

/-!
# The `ψ₂` bound for Lipschitz functions of a Gaussian vector: proof

The proposition coincides with Gaussian concentration, so
`GaussianConcentration.gaussian_concentration` proves it.
-/

universe u

namespace NumStability.HDP.Contract.GaussianLipschitzPsiTwoBound

/-- The `ψ₂` bound for Lipschitz functions of a standard Gaussian vector, at the optimal
Lipschitz constant. -/
theorem contract :
    gaussianLipschitzPsiTwoBoundStatement.{u} :=
  GaussianConcentration.gaussian_concentration.{u}

end NumStability.HDP.Contract.GaussianLipschitzPsiTwoBound

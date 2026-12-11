import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.LogarithmIntegralRepresentation.Signature
import ComputationalMathematics.Analysis.SpecialFunctions.Log.Integral

/-!
# An integral representation of the logarithm: proof

The integrand `1/(1 + t) - 1/(x + t)` has antiderivative `log (1 + t) - log (x + t)`, which tends
to zero as `t → ∞`. Since the integrand has constant sign it is Lebesgue integrable, and the
fundamental theorem of calculus for improper integrals gives the value `log x`.
-/

namespace NumStability.HDP.Contract

/-- `log x = ∫_{(0, ∞)} (1/(1 + t) - 1/(x + t)) dt` for every `x > 0`. -/
theorem logarithm_integral_representation : logarithmIntegralRepresentationStatement := by
  exact NumStability.RealLogIntegral.positive_log_integral

end NumStability.HDP.Contract

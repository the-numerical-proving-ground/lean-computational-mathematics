import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixExponentialRemainderExpectation.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixExponentialQuadraticBound.Contract
import ComputationalMathematics.HDP.Matrix.RealSpectral.PolynomialExpectation

/-!
# Proof of the deterministic and expected quadratic bounds

The deterministic bound is the quadratic upper bound for a single bounded symmetric matrix.
The expected bound is
`PolynomialExpectation.integral_exp_le_quadratic_secondMoment_of_window`; there the moments are
integrable because `X` is measurable and bounded, and the linear term vanishes since
`𝔼 X = 0`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract

/-- The deterministic and the expected quadratic bounds for the matrix exponential. -/
theorem matrix_exponential_remainder_expectation :
    matrixExponentialRemainderExpectationStatement.{u} := by
  refine ⟨matrix_exponential_quadratic_bound, ?_⟩
  intro n Ω _ μ _ X K hm hsym hmean hK hb theta hwindow
  exact NumStability.HDP.Matrix.RealSpectral.PolynomialExpectation.integral_exp_le_quadratic_secondMoment_of_window
    μ hm hsym hmean hK hb theta hwindow

end NumStability.HDP.Contract

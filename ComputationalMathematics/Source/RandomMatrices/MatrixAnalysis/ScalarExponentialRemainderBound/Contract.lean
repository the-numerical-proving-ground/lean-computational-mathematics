import ComputationalMathematics.HDP.Matrix.RealSpectral.ExponentialBounds
import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.ScalarExponentialRemainderBound.Signature

/-!
# A quadratic bound for the scalar exponential: proof

Comparing the tail of the exponential series with a geometric series gives the first
inequality. The uniform bound for `|x| ≤ K` covers both signs of `θ` and every point of the
closed interval, with the coefficient `(θ²/2) / (1 - |θ| K / 3)`.
-/
namespace NumStability.HDP.Contract

/-- Both quadratic upper bounds for the scalar exponential. -/
theorem scalar_exponential_remainder_bound : scalarExponentialRemainderBoundStatement := by
  constructor
  · intro z hz
    have h := NumStability.HDP.Scalar.IndependentSums.Bernstein.exp_le_one_add_add_geometric hz
    convert h using 1; ring
  · intro K hK theta hwindow x hx
    exact NumStability.HDP.Matrix.RealSpectral.ExponentialBounds.scalar_exp_mul_le_quadratic
      ((lt_div_iff₀ hK).mp hwindow) hx

end NumStability.HDP.Contract

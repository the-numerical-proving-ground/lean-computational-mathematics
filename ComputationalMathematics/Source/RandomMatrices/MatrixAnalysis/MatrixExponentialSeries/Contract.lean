import ComputationalMathematics.HDP.Matrix.RealSpectral.PowerSeries
import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.MatrixExponentialSeries.Signature

/-!
# The spectral exponential as a matrix power series: proof

In every finite dimension, the limit of the partial sums of the matrix exponential series,
identity term included, is the finite spectral sum `∑ᵢ e^{λᵢ} uᵢ uᵢᵀ`.
-/

namespace NumStability.HDP.Contract

/-- The matrix exponential series of a real symmetric matrix sums to its spectral
exponential. -/
theorem matrix_exponential_series : matrixExponentialSeriesStatement := by
  intro n X lam U h
  exact NumStability.HDP.Matrix.RealSpectral.spectralSum_exp_series_matrix h

end NumStability.HDP.Contract

import ComputationalMathematics.HDP.Matrix.RealSpectral.ExponentialBounds
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixExponentialQuadraticBound.Signature

/-!
# Proof of the quadratic upper bound for the matrix exponential

The spectral image exists by the real spectral theorem. The inequality is
`ExponentialBounds.spectralExp_le_quadratic`, which applies the scalar bound
`exp(θ x) ≤ 1 + θ x + g x²` for `|x| ≤ K` to the eigenvalues of `X`.
-/
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The quadratic upper bound for the exponential of a bounded symmetric matrix. -/
theorem matrix_exponential_quadratic_bound : matrixExponentialQuadraticBoundStatement := by
  intro n K hK theta hwindow X hX hbound
  obtain ⟨E, hE, _⟩ := existsUnique_spectralImage n X (fun x => Real.exp (theta * x)) hX
  refine ⟨⟨E, hE⟩, ?_⟩
  intro E hE
  exact ExponentialBounds.spectralExp_le_quadratic ((lt_div_iff₀ hK).mp hwindow) hbound hE

end NumStability.HDP.Contract

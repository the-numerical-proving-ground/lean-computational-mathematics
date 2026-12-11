import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Quadratic upper bound for the matrix exponential

Let `K > 0`, let `θ` be real with `|θ| < 3 / K` (both signs allowed), and let `X` be a real
symmetric `n × n` matrix with `‖X‖ ≤ K` in the Euclidean operator norm. Then a spectral image
`E` of `X` under `x ↦ exp(θ x)` exists, and every such `E` satisfies
`E ≤ I + θ X + g X²` in the positive semidefinite order, where
`g = (θ² / 2) / (1 - |θ| K / 3)`.
-/
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The quadratic upper bound `exp(θ X) ≤ I + θ X + g X²`, `g = (θ² / 2) / (1 - |θ| K / 3)`, for
a symmetric matrix `X` with `‖X‖ ≤ K` and `|θ| < 3 / K`. -/
def matrixExponentialQuadraticBoundStatement : Prop :=
  ∀ (n : ℕ) (K : ℝ), 0 < K → ∀ theta : ℝ, |theta| < 3 / K →
    ∀ X : RealMatrix n, RawSymmetric X →
      NumStability.realMatrixOperatorNorm X ≤ K →
      (∃ E : RealMatrix n, RawSpectralImage X (fun x => Real.exp (theta * x)) E) ∧
      ∀ E : RealMatrix n, RawSpectralImage X (fun x => Real.exp (theta * x)) E →
        RawPSD (((1 : RealMatrix n) + theta • X +
          ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) • X ^ 2) - E)

end NumStability.HDP.Contract

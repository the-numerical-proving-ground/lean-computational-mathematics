import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaDefs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix

/-! # Operator norm of a real symmetric matrix through its eigenvalues

For a real symmetric `n × n` matrix `A` with `n ≥ 1`, orthonormal spectral data exist, and for
every orthonormal spectral decomposition `(λ, U)` of `A` the maximum of `|λᵢ|` is attained,
equals the Euclidean operator norm `‖A‖`, and equals `max (λ_max(A), λ_max(-A))`, where
`λ_max` is the largest eigenvalue.
-/
noncomputable section
namespace NumStability.HDP.Contract.SymmetricOperatorNormEigenvalueExtrema
open NumStability.HDP.Matrix.RealSpectral

/-- In positive dimension, `‖A‖ = maxᵢ |λᵢ| = max (λ_max(A), λ_max(-A))` for every orthonormal
spectral decomposition of a real symmetric matrix `A`. -/
def symmetricOperatorNormExtremaStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : RealMatrix n, RawSymmetric A →
    (∃ (lam : Fin n → ℝ) (U : RealMatrix n), RawSpectralData A lam U) ∧
    ∀ (lam : Fin n → ℝ) (U : RealMatrix n), RawSpectralData A lam U →
      (∃ i : Fin n, |lam i| = sSup (Set.range (fun j => |lam j|))) ∧
      NumStability.realMatrixOperatorNorm A = sSup (Set.range (fun i => |lam i|)) ∧
      sSup (Set.range (fun i => |lam i|)) =
        max (largestEigenvalue A) (largestEigenvalue (-A))

end NumStability.HDP.Contract.SymmetricOperatorNormEigenvalueExtrema
